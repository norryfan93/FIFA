#!/usr/bin/env python3
"""Statistical replication of inter-city match-access connectivity.

Python 3.10+, standard library only. Put the two files together and run
    python3 analysis.py
    python3 analysis.py --data data.zip --out results

Read aggregate observations and the archived 500 draws per specification.
Recompute Tables 1-2, S1-S7 and the numerical inputs to Figures 1, S1 and S2.
Outputs are machine-readable CSV files with full precision for later formatting.
A new output folder is used on each run. No network access or extraction.
The supplied inputs start after ledger processing and graph randomization.
This script neither generates new random graphs nor renders map artwork.
"""
import argparse
import csv
import hashlib
import io
import math
import statistics as stats
import zipfile
from bisect import bisect_right
from collections import defaultdict
from itertools import accumulate
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "data.zip"
SHA256 = "b5b38ac8d59b53d32de4a9d2ac1d9d649621508dfb79cc9130f2b4bc0cc34953"
B = 500
SEED = 64260912
N = 16
OBS, MATCHED, JOINT = "Observed", "B2-P", "B3-TK-final"
FULL, TRIM = "full", "degree_le_10"
MODELS = ["B1", "B2", MATCHED, "B3-G", "B3-T-final", "B3-K", "B3-T-time", JOINT]
JOBS = [(FULL, m) for m in MODELS] + [(TRIM, m) for m in (MATCHED, JOINT)]
STAGES = {"GG": "Group to Group", "GK": "Group to Knockout", "KK": "Knockout to Knockout"}
SUBSETS = [*STAGES, "shared", "different", "fixed", "positive", "ge24", "ge48",
           "h24_96", "reverse", "equal"]
mean = stats.fmean


def check(ok, message):
    if not ok:
        raise ValueError(message)


def read_rows(archive, name):
    with archive.open(name + ".csv") as f:
        yield from csv.DictReader(io.TextIOWrapper(f, encoding="utf-8", newline=""))


def matrices(archive, name, keys):
    """Stream one directed matrix at a time in row-major order."""
    with archive.open(name + ".csv") as f:
        reader = csv.reader(io.TextIOWrapper(f, encoding="utf-8", newline=""))
        cols = [f"c{i+1:02d}_{j+1:02d}" for i in range(N) for j in range(N)]
        check(next(reader) == keys + cols, "Unexpected matrix column order")
        for row in reader:
            kind = float if name == "subsets" and row[1] == "equal" else int
            values = list(map(kind, row[len(keys):]))
            check(len(values) == N*N and min(values) >= 0, "Invalid city matrix")
            yield row[:len(keys)], values


def km(a, b):
    lat1, lon1, lat2, lon2 = map(math.radians, (*a, *b))
    h = (math.sin((lat2-lat1)/2)**2 +
         math.cos(lat1)*math.cos(lat2)*math.sin((lon2-lon1)/2)**2)
    return 2 * 6371.0088 * math.asin(math.sqrt(min(h, 1.0)))


def percentile(ordered, q):
    """Linear empirical quantile, using zero-based position (n-1)q."""
    pos = (len(ordered)-1)*q
    i = int(pos)
    return ordered[i] + (pos-i)*(ordered[math.ceil(pos)]-ordered[i])


def reference(draws):
    check(len(draws) == B and all(map(math.isfinite, draws)), "Incomplete benchmark")
    ordered = sorted(draws)
    return dict(reference_mean=mean(draws), p025=percentile(ordered, .025),
                p975=percentile(ordered, .975))


def compare(observed, draws):
    ref = reference(draws)
    delta = observed - ref["reference_mean"]
    lo = sum(v <= observed + 1e-10 for v in draws)
    hi = sum(v >= observed - 1e-10 for v in draws)
    sd = stats.stdev(draws)
    return dict(observed=observed, **ref, observed_minus_reference=delta,
                reference_sd=sd, standardized_difference=delta/sd if sd else "",
                p_two_sided=min(1., 2*(min(lo, hi)+1)/(B+1)))


def holm(ps):
    adjusted = [0.]*len(ps)
    last = 0.
    for rank, i in enumerate(sorted(range(len(ps)), key=ps.__getitem__)):
        last = max(last, min(1., (len(ps)-rank)*ps[i]))
        adjusted[i] = last
    return adjusted


def summarize(matrix, pairs, equal=False, ecdf=False):
    """Pairs are sorted by distance. Exclude the diagonal only for distances."""
    counts = [matrix[i*N+j] + matrix[j*N+i] for _, i, j in pairs]
    n = math.fsum(counts) if equal else sum(counts)
    check(n > 0, "No inter-city observations")
    avg = math.fsum(d*c for (d, _, _), c in zip(pairs, counts))/n
    if equal:
        check(abs(n-round(n)) < 1e-6, "Wallet weight error")
        return dict(mean_km=avg, wallets=round(n))
    cumulative = list(accumulate(counts))
    # Median of individual transitions, including multiplicity.
    med = mean(pairs[bisect_right(cumulative, r)][0] for r in ((n-1)//2, n//2))
    total = sum(matrix)
    result = dict(transitions=total, inter_n=n, same_city_pct=100*(total-n)/total,
                  mean_km=avg, median_km=med,
                  within_500_pct=100*sum(c for p, c in zip(pairs, counts) if p[0] <= 500)/n)
    if ecdf:
        result["ecdf"] = [v/n for v in cumulative]
    return result


def load_networks(z, pairs):
    networks, groups = defaultdict(dict), defaultdict(dict)
    joint_counts, stage_counts = {}, {}
    for (net, model, number), mat in matrices(z, "networks", ["network", "model", "draw"]):
        r = int(number)
        key = net, model
        check(r not in networks[key], "Duplicate draw")
        check(sum(mat) == (19091 if net == FULL else 16234), "Wrong transition total")
        detailed = net == FULL and model in (OBS, MATCHED, JOINT)
        networks[key][r] = summarize(mat, pairs, ecdf=detailed)
        if net == FULL and model in (OBS, JOINT):
            joint_counts[r] = mat
    expected = set(range(B))
    check(set(networks) == set(JOBS) | {(FULL, OBS), (TRIM, OBS)}, "Unexpected models")
    for key, rows in networks.items():
        check(set(rows) == ({-1} if key[1] == OBS else expected), f"Missing draws {key}")
    for (number, scope), mat in matrices(z, "subsets", ["draw", "subset"]):
        r = int(number)
        check(r not in groups[scope], "Duplicate subset")
        groups[scope][r] = summarize(mat, pairs, equal=scope == "equal")
        if scope in STAGES and r == -1:
            stage_counts[scope] = mat
    check(set(groups) == set(SUBSETS), "Incomplete subset list")
    for scope, rows in groups.items():
        check(set(rows) == expected | {-1}, f"Incomplete subset {scope}")
    for r, mat in joint_counts.items():
        for labels in (STAGES, ["shared", "different"]):
            check(sum(groups[k][r]["transitions"] for k in labels) == sum(mat),
                  f"Non-exhaustive categories at draw {r}")
    return networks, groups, joint_counts, stage_counts


def sample(z, observed, subsets):
    deg = [{k: int(v) for k, v in row.items()} for row in read_rows(z, "degrees")]
    audit = {r["measure"]: int(r["count"]) for r in read_rows(z, "audit")}
    multi = sum(r["wallets"] for r in deg if r["degree"] > 1)
    fixed = sum(r["multi_city"] for r in deg)
    edges = sum(r["degree"]*r["wallets"] for r in deg)
    wallets = sum(r["wallets"] for r in deg)
    shared = sum(r["all_share_team"] for r in deg)
    same = observed["transitions"]-observed["inter_n"]
    single_same = sum((r["degree"]-1)*(r["wallets"]-r["multi_city"]) for r in deg)
    check(edges-wallets == observed["transitions"], "Degree totals disagree")
    check((edges, wallets, multi, fixed, shared) == (40712, 21621, 8422, 4312, 864),
          "Cohort mismatch")
    check(subsets["fixed"][-1]["transitions"]-observed["inter_n"] == same-single_same,
          "Fixed group check failed")
    mult = {int(r["tokens_per_pair"]): int(r["pairs"]) for r in read_rows(z, "multiplicity")}
    tokens = sum(k*v for k, v in mult.items())
    check(tokens == audit["terminal_sink_tokens"] and sum(mult.values()) == edges,
          "Token totals disagree")
    out = dict(**audit, wallets=wallets, wallet_match_links=edges, multi_match=multi,
               multi_city=fixed, multi_match_single_city=multi-fixed,
               over_ten_wallets=sum(r["wallets"] for r in deg if r["degree"] > 10),
               transitions=edges-wallets, same_city=same, inter_city=observed["inter_n"],
               single_city_contribution=single_same, single_city_contribution_pct=100*single_same/same,
               all_matches_share_team=shared, all_matches_share_team_pct=100*shared/multi,
               extra_tokens=tokens-edges, multi_token_links=edges-mult[1],
               multi_token_pct=100*(edges-mult[1])/edges, tokens_per_link=tokens/edges,
               median_tokens=stats.median([k for k,v in mult.items() for _ in range(v)]),
               max_tokens=max(mult))
    for r in read_rows(z, "advance"):
        key = r["specification"]+"_"+r["unit"].replace(" ", "_")
        out[key+"_at_least_7d_count"] = int(r["at_least_7d_count"])
        out[key+"_at_least_7d_pct"] = 100*int(r["at_least_7d_count"])/int(r["n"])
        out[key+"_median_days"] = float(r["median_days"])
    gaps = list(read_rows(z, "kickoff_gaps"))
    for col in ("transitions", "inter_city"):
        days = sorted(int(r["gap_seconds"])/86400 for r in gaps for _ in range(int(r[col])))
        check(len(days) == out[col], "Kickoff denominators disagree")
        for pct in (25, 50, 75):
            out[f"{col}_p{pct}_days"] = percentile(days, pct/100)
        out[col+"_simultaneous"] = days.count(0)
        out[col+"_under_24h"] = sum(v < 1 for v in days)
    return out


def diagnostics(z):
    mobility = {(r["network"],r["model"]): r for r in read_rows(z,"mobility")}
    collected = defaultdict(dict)
    for row in read_rows(z, "diagnostics"):
        key = row["network"], row["model"]
        r = int(row["draw"])
        check(int(row["seed"]) == SEED+r and r not in collected[key], "Seed/draw mismatch")
        check(all(v == "True" for k,v in row.items() if k.endswith("_ok")), "Failed graph check")
        e = int(mobility[key]["edges"])
        a, t = int(row["accepted"]), int(row["attempted"])
        check(0 < a <= t and e == (40712 if key[0] == FULL else 37682), "Invalid counts")
        target = {"B1":4, "B2":10}.get(key[1])
        check(a == target*e if target else t == 160*e, "Stopping rule mismatch")
        collected[key][r] = (100*a/t, 100*float(row["observed_edge_overlap_share"]))
    check(set(collected) == set(JOBS), "Missing diagnostics")
    for key in JOBS:
        check(set(collected[key]) == set(range(B)), "Incomplete diagnostic sample")
        acc, overlap = zip(*collected[key].values())
        rule = {"B1":"4E accepted", "B2":"10E accepted"}.get(key[1], "160E proposed")
        yield dict(**mobility[key], stopping_rule=rule, draws=B,
                   acceptance_pct=mean(acc), retained_pct=mean(overlap))


def describe(net, metric):
    return [net[r][metric] for r in range(B)]


def tables(networks, subsets):
    observed = networks[FULL, OBS][-1]
    by_model = {m: networks[FULL, m] for m in MODELS}
    initial = mean(describe(by_model[MATCHED], "mean_km")) - observed["mean_km"]
    t1, t2, s2, s3, s4, s6 = [], [], [], [], [], []
    for model, draws in by_model.items():
        means = describe(draws, "mean_km")
        gap = mean(means)-observed["mean_km"]
        s4.append(dict(model=model, draws=B, same_city_pct=mean(describe(draws,"same_city_pct")),
                       **reference(means), gap_km=gap, first_250_km=mean(means[:250]),
                       last_250_km=mean(means[250:]),
                       attenuation_vs_B2P_pct=100*(1-gap/initial) if model.startswith("B3") else ""))
        if model in (MATCHED, JOINT):
            for metric in ("same_city_pct", "mean_km", "median_km", "within_500_pct"):
                t1.append(dict(model=model, metric=metric,
                               **compare(observed[metric], describe(draws, metric))))
    for label, title in STAGES.items():
        rows = subsets[label]
        item = compare(rows[-1]["mean_km"], describe(rows, "mean_km"))
        t2.append(dict(stage=title, inter_n=rows[-1]["inter_n"], **item,
                       gap_km=-item["observed_minus_reference"]))
    # Subtract within each draw, retaining the covariance between stage means.
    for a, b in (("GK","GG"), ("KK","GG"), ("KK","GK")):
        diffs = [subsets[a][r]["mean_km"]-subsets[b][r]["mean_km"] for r in range(-1,B)]
        s3.append(dict(contrast=f"{a} minus {b}", **compare(diffs[0], diffs[1:])))
    for row, p in zip(s3, holm([v["p_two_sided"] for v in s3])):
        row["p_holm"] = p
    for scope in ("fixed","degree_le_10","equal","positive","reverse","ge24","ge48",
                  "h24_96","information_time"):
        model = JOINT
        if scope == "degree_le_10":
            obs, draws = networks[TRIM, OBS][-1], networks[TRIM, JOINT]
        elif scope == "information_time":
            model = "B3-T-time"
            obs, draws = observed, by_model[model]
        else:
            draws = subsets[scope]
            obs = draws[-1]
        test = compare(obs["mean_km"], describe(draws, "mean_km"))
        s2.append(dict(specification=scope, model=model, **test,
                       gap_km=-test["observed_minus_reference"]))
    for scope in ("shared","different"):
        draws = subsets[scope]
        obs = draws[-1]
        test = compare(obs["mean_km"], describe(draws, "mean_km"))
        s6.append(dict(team_overlap=scope, transitions=obs["transitions"],
                       same_city_pct=obs["same_city_pct"], inter_n=obs["inter_n"],
                       **test, gap_km=-test["observed_minus_reference"]))
    return {"Table_1": t1, "Table_2": t2, "Table_S2": s2, "Table_S3": s3,
            "Table_S4": s4, "Table_S6": s6}


def plot_data(cities, pairs, networks, joint, stages, output):
    """Produce the statistical layers of the three figures, without GIS geometry."""
    labels = [c["display_label"] for c in cities]
    corridors = []
    for _, i, j in pairs:
        a, b = i*N+j, j*N+i
        count = joint[-1][a]+joint[-1][b]
        values = [joint[r][a]+joint[r][b] for r in range(B)]
        # Integer numerator avoids rounding the expectation before subtraction.
        excess = (count*B-sum(values))/B
        band = "above" if excess > 25 else "below" if excess < -25 else "near"
        corridors.append(dict(city_a=labels[i], city_b=labels[j], observed=count,
                              expected=mean(values), observed_minus_expected=excess,
                              a_to_b=joint[-1][a], b_to_a=joint[-1][b], band=band,
                              width_pt=.22+1.96*math.sqrt(count/1028)))
    ids = {c["display_label"]: c["city_id"] for c in cities}
    corridors.sort(key=lambda x: (-x["observed"], ids[x["city_a"]], ids[x["city_b"]]))
    for rank, row in enumerate(corridors, 1):
        row.update(rank=rank, displayed=rank <= 35)
    output["Figure_1_pairs"] = corridors
    output["Table_S7"] = [{k: row[k] for k in ("city_a","city_b","observed","expected",
                            "observed_minus_expected")} for row in corridors[:20]]
    ecdf = []
    for model in (OBS, MATCHED, JOINT):
        series = networks[FULL, model]
        for pos, dist in enumerate([0.] + [p[0] for p in pairs] + [4750.]):
            points = [s["ecdf"][min(pos,len(pairs))-1] if pos else 0. for s in series.values()]
            values = (dict(reference_mean=points[0], p025="", p975="") if model == OBS
                      else reference(points))
            ecdf.append(dict(model=model, distance_km=dist, cumulative_share=values["reference_mean"],
                             p025=values["p025"], p975=values["p975"]))
    output["Figure_S1_A"] = ecdf
    output["Figure_S1_B"] = [dict(model=OBS, mean_km=networks[FULL, OBS][-1]["mean_km"],
                                  p025="", p975="")] + [
        dict(model=row["model"], mean_km=row["reference_mean"], p025=row["p025"], p975=row["p975"])
        for row in output["Table_S4"]]
    for row in output["Figure_S1_B"]:
        sampled = networks[FULL, row["model"]]
        counts = [v["inter_n"] for v in sampled.values()]
        row.update(inter_city_n_min=min(counts), inter_city_n_max=max(counts))
    for model in (OBS, MATCHED, JOINT):
        curve = [r for r in ecdf if r["model"] == model]
        area = math.fsum((1-a["cumulative_share"])*(b["distance_km"]-a["distance_km"])
                         for a,b in zip(curve,curve[1:]))
        target = mean(x["mean_km"] for x in networks[FULL, model].values())
        check(abs(area-target) < 1e-8, "ECDF and mean distance disagree")
    arrows = []
    for stage in STAGES:
        mat = stages[stage]
        ordered = sorted((-v, k//N, k%N) for k,v in enumerate(mat) if k//N != k%N)
        for rank, (negative, i, j) in enumerate(ordered[:12],1):
            arrows.append(dict(stage=stage, rank=rank, origin=labels[i], destination=labels[j],
                               origin_id=i+1, destination_id=j+1, count=-negative,
                               width_pt=.15+.072*math.sqrt(-negative), highlighted=rank <= 5))
    output["Figure_S2"] = arrows


def analyse(path):
    check(hashlib.sha256(path.read_bytes()).hexdigest() == SHA256,
          "Unexpected data file. Use the original ZIP supplied with this program.")
    with zipfile.ZipFile(path) as z:
        for line in z.read("SHA256SUMS").decode().splitlines():
            digest, name = line.split("  ",1)
            check(hashlib.sha256(z.read(name)).hexdigest() == digest, name)
        cities = list(read_rows(z,"cities"))
        check([int(c["map_number"]) for c in cities] == list(range(1,N+1)), "City order")
        coords = [(float(c["latitude"]), float(c["longitude"])) for c in cities]
        pairs = sorted((km(coords[i], coords[j]), i, j) for i in range(N) for j in range(i+1,N))
        networks, subsets, joint, stages = load_networks(z, pairs)
        obs = networks[FULL, OBS][-1]
        counts = sample(z, obs, subsets)
        counts.update(host_cities=len(cities), fixtures=sum(int(c["matches"]) for c in cities))
        output = tables(networks, subsets)
        output["Table_S1"] = [dict(measure=k, value=v) for k,v in counts.items()]
        output["Table_S5"] = list(diagnostics(z))
    plot_data(cities, pairs, networks, joint, stages, output)
    corridors = output["Figure_1_pairs"]
    top = sum(row["observed"] for row in corridors[:35])
    results = output["Table_S4"][-1]
    check([sum(r["count"] for r in output["Figure_S2"] if r["stage"] == stage)
           for stage in STAGES] == [1622, 626, 1000], "Directed corridor check")
    check(round(results["attenuation_vs_B2P_pct"],2) == 70.94, "Attenuation check")
    check(counts["contracts"] == 393 and counts["fixtures"] == 104, "Cohort coverage")
    check(obs["inter_n"] == sum(r["observed"] for r in corridors) == 10967, "Inter-city total")
    check([r["inter_n"] for r in output["Table_2"]] == [5765,1922,3280], "Stage counts")
    check(round(obs["mean_km"],1) == 1714.5 and round(results["reference_mean"],1) == 1843.7,
          "Mean distance check")
    check(top == 7615 and corridors[0]["observed"] == 1028 and
          round(corridors[0]["expected"],1) == 890.4, "Figure 1 check")
    check([round(r["p_holm"],5) for r in output["Table_S3"]] == [0.01198]*3,
          "Paired contrast check")
    print(f"{counts['wallet_match_links']:,} links | {counts['wallets']:,} wallets | "
          f"{counts['transitions']:,} transitions | {obs['inter_n']:,} inter-city")
    print(f"Observed {obs['mean_km']:,.1f} km | Joint {results['reference_mean']:,.1f} km | "
          f"Gap {results['gap_km']:.1f} km | Reduction {results['attenuation_vs_B2P_pct']:.2f}%")
    print(f"Top 35 pairs: {top:,} ({100*top/obs['inter_n']:.2f}%) | "
          f"{len(JOBS)*B:,} random networks checked")
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--data", type=Path, default=DATA, help="Original data ZIP")
    parser.add_argument("--out", type=Path, default=HERE/"results", help="Output directory")
    parser.add_argument("--check-only", action="store_true", help="Validate and calculate without writing files")
    args = parser.parse_args()
    results = analyse(args.data)
    if args.check_only:
        return
    target = args.out
    i = 1
    while target.exists():
        i += 1
        target = args.out.with_name(args.out.name + f"_{i}")
    target.mkdir(parents=True)
    for name, rows in sorted(results.items()):
        with (target/(name+".csv")).open("x", encoding="utf-8", newline="") as f:
            writer = csv.DictWriter(f, fieldnames=list(rows[0]))
            writer.writeheader()
            writer.writerows(rows)
    print(f"Wrote {len(results)} CSV files to {target}")


if __name__ == "__main__":
    main()
