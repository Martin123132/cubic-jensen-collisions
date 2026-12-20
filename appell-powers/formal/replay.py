"""Offline check of this packet. Requires Python >= 3.10, Git and prebuilt mathlib."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import sys

ROOT = Path(__file__).resolve().parent
MATHLIB = "85e3a25e006c35636f0e53b0e9296caca2685bc0"
A7 = {
    "Core.lean": "41dba254f0f3c7895c957ed465b4b760dd8ae2ca5da562bef39cb16732942ff0",
    "Series.lean": "334e35d7cdd292850cc5ee5b5d85fcbb49eb64782d0c714ea7b1c8dc1a4f9cb0",
    "Jets.lean": "bc372937ded627918eb7ca1ae2cad971e8c7cecb8a6f12e89f9e21aa132f6370",
    "Bounds.lean": "ebf9632828beb1cfe4f1303b6fb8f46835e0eabb15c6352a240142a29b77718e",
    "Existence.lean": "a6f3f1a73f01bbfb7768ad1fb7efb33bf70ce28c1e76bb4ce4285f8c1b7c77a8",
    "Bridge.lean": "6f984cd2cf28b7062fa61fa4f4899ed32435cb7b03af482a18cecd19ce1e0ad5",
    "Signs.lean": "128876f5db1960a27a2e5f73a5f9decdf2c66b5c3cec7c495270a0f4f69c3c6d",
    "Ladder.lean": "56225834a88e1e8b1e6322a9872c56042d25eaa4bd76947b43eca838b8d639ef",
    "Descent.lean": "01409556e9e939056a3fc01d11e52e95551e673ec717abbdc1ae5a9ea3d863e8",
    "Approx.lean": "e0d19ae6fcd469e48ebb4d1b0d8c3a1ab03e4711a9e1e43ba7e7878ac7d9ca45",
    "Limit.lean": "556e2a26b42d8684bf9bf26db1ba6549b27e7b280e60638f0628f4e071fed308",
    "Exclusion.lean": "14abd13ee1982d00fc285c5ee388b61bd6ef509dadd737d6e75c3918eb0afd83",
    "Boundary.lean": "d915986fd9c531dca8131bcbe0d9adfa3397f9580a57e3585c88bb88c18da69d",
    "Strict.lean": "248a77a61dd4cc30c4a1b628e4698662a9d2da7c7de799171943e7ee5e40f3e7",
    "Ordering.lean": "7cbe1d9259b1db5b679fd871f2747af75f1f678b30a4c754ce5be924a34109fa",
    "Rightmost.lean": "5dc96a486814145952463b314403e00149b250eede9b99f0bc6abc110019295c",
    "Heat.lean": "1df02633631da0a86872cbc55e89aaae2c25a31c0ae0f064a5c76b82444345fc",
    "FirstOrder.lean": "e9fed8f443fd4044f5f8dbcfa01aa893da73561ff845f27b17d622a6a615c0ef",
    "ContactFactor.lean": "a4b9e06dfd21a99b3934af5fad9bb2e1bc3e8b5140f4151f606dc540c3463efc",
    "ClockSimple.lean": "4e28a19a7751bba74022e98142b281656701624e064afa865bdae6974557b95f",
    "Discriminant.lean": "b8db52902e6e81401148e21122e566768dab6d78d3e009b35c960e9872edc75d",
    "Division.lean": "36b3d33f9f51a610bff63a75d052dfcaea40ef511ef14d1cb87575ae34a40c9f",
    "Chart.lean": "a48f52943c6c83718f2bf3430254583cc34d52039e22d39cda8fff4856169070",
    "Branches.lean": "820717987b477195b9764dc9ce477b746329c83ef70220505a6cbe4b1beb2ce7",
    "Directions.lean": "573789dedec64f7e489665615edf45ecf047a97c34694ecc7ec41e353aa75ec4",
    "Pair.lean": "a777dc76cf87d7e8884ec7c3b9469a26c96a0704a81ca480ce562cf49a7a7627",
    "SplitHeat.lean": "2814eb82635613caadb66b78e06460067e48c7e4b3e50add299145d12c7f0e29",
    "Splitting.lean": "33f017b71782baa708ea78ba95ac7388a07f07e60b38c3f3f1f19e304c589266",
    "Ray.lean": "1dd08b9cdf7df39e076eba966341445299d40ec9c7a484451f7a6564f87a2067",
    "TopPair.lean": "53acb0fbf91d6250d33251c27ede01bc6f296d57232f40428a64eab5fede4e5b",
    "Jumps.lean": "8f6c8f2366b73a1e2d37ab1598f57aae83512a645ca3982be4346158697115ad",
    "Switch.lean": "bbb755f1c86eff982b11fe949d32e80da4f7cc2eef662e81ed38898b06508ea7",
    "ColdSigns.lean": "8cb9817770ca842e2d166ff8d341f0eaa56c0020d14b436377ee24440c319a6d",
    "Family.lean": "9962cdd3af1cab7d139e960e5323e14e23c6de7286e2cfc63b49ac1275112c71",
    "Scale.lean": "82003b28231d67b9d6d94e5b30d96af481a77525ca93acbe43650ca5a5b6f68f",
    "ColdEnd.lean": "4bb91c9bc5db6688f8de65ad3818c27389f33f98f1b3d8299a469be670d3f3df",
    "Sturm.lean": "c7adc0d661dc3ca8fce35ccb1488f5b2df821e84a5914b3d6a1c704faa28a3d5",
    "Endpoints.lean": "d941d50e9320d8e47606db65013e65f98794dc4580464dab5c0131e6c7fb2b69",
    "Persist.lean": "d6599b4f6f1895b0283ab843b773f7e0a32cf30615687781b93f7fd03ceba76c",
    "Confine.lean": "6b0a44da03091bdd498b2b9865deea7e4da96404f460abc7dd315e0aafee84e8",
    "Boxes.lean": "e848dd6db4b456e0a85c28b633f30812aaf8d360ab90170dfde07833a036b6be",
    "Stable.lean": "f46e8ef48960444d0fe088c061bfe2889a70c1647882f79fa6be5786aec2c452",
    "Events.lean": "af52bf78202923dbd20af362c7e7d990670e9ea1e1932ff5a5321faac317075b",
    "Far.lean": "6c891283ae71c36b737718ca44b791933f53021b7150dee49ed7c4f9c310c1f9",
    "Outside.lean": "284c2a1c85392f6dffd8209a671ee83e84c33272ba475d96b62fa9cb72dc1a9a",
    "DropPair.lean": "e21772c27daa8412499fe12c68d4f87ca3f7fe316c5aeb1d222948f262285e36",
    "Conservation.lean": "102aecb76332587ecd0f543cf17a1b34e88a0f4909865cf0c35da0ae84a7af51",
    "HeatCensus.lean": "20fee795c96c0ccd59da11cac20b88566012705371ba0b964ebe518c0e5e396b",
    "PowerPoly.lean": "540da2a6c1ab94f5e2f474e1e57527539cd3b072e67b73a8c2d72b3ee176a6e5",
    "PowerScale.lean": "75f1dcdae33b5b1fa99b6b4157375973865407f308b341ef7953bc2ff5083091",
    "PowerSeriesID.lean": "30e63c7b455a1535d277a7cef1e16d6327f27cb2e623828a390344ad006e0b2f",
    "ClockMap.lean": "39b866f43d19c7fd0d4ec2d5ee7a9d921428fda3a91563336ee515f57ff888d3",
    "HermTime.lean": "8c393e1cc109b5761d8ae93b15cb209e92d63f3bec7d4e71cf1bb10fdd79a1f0",
    "PowerCensus.lean": "e3033614286f4a7c35401e242732d635972ddb30c7427c9441d591c69591535b",
    "DiscForm.lean": "7fa3a62b1513ca04d471a410e1bcba54997a478a466c2acae1bc140a4401c8fb",
    "HeatOrder.lean": "26e68ab21d4372751350502e6d03e20997ccf64c87931633f750e761bc584b8f",
    "Origin.lean": "132d93ab3e8a93c0d33401bf57fa47472078a219703c2c676f8e596ad381b4b3",
    "PowerSimple.lean": "0557e32362e7444a606aad213630b8c7b79b165953ffaeb248170b31218e100a",
    "Degree.lean": "edef56b50843504738ea98cd3224996bc069c76685eb96c979be11a5c8258ff3",
    "Reduced.lean": "8da2053e614752d1cb06470255168153d3140c00afe93cd795ddcbce082cfcf8"
}
LIBS = "mathlib batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible".split()
REPORTS = {
    "Core": "consecutive appell noTriple determinant double_iff",
    "Series": "exponential_eq",
    "Jets": "Solves.jet_eq Solves.contact_deriv single_jet_warning",
    "Bounds": "Construction.converges",
    "Existence": "entire_pair entire_iff",
    "Bridge": "cubic_wronskian two_solutions cubic_double_iff cubic_second_ne one_solution_is_not_enough",
    "Signs": "Edge.row_signs",
    "Ladder": "Edge.H_ne Edge.finite_row",
    "Descent": "Edge.all_nonzero Edge.full_nonzero",
    "Approx": "Edge.approximants",
    "Limit": "Edge.witness",
    "Exclusion": "entire_witness multiple_real real_and_double",
    "Boundary": "Boundary.ode Boundary.energy_deriv Boundary.end_limit",
    "Strict": "Boundary.rise Boundary.right_tail Boundary.left_tail",
    "Ordering": "Boundary.past_zero Boundary.no_root_right",
    "Rightmost": "rightmost unique_contact collision_location",
    "Heat": "Event.shape Event.specialize Event.heat",
    "FirstOrder": "Event.reduction Event.eval_lift",
    "ContactFactor": "Event.residual_unit",
    "ClockSimple": "Event.moving_factor Event.clock_simple",
    "Discriminant": "Event.discr_identity discr_contact simple_heat real_event",
    "Division": "Split.division",
    "Chart": "Split.inverse_curve",
    "Branches": "Split.normal_form Split.parametrization",
    "Directions": "Split.tangent Split.horizontal Split.vertical Split.gap_rate",
    "Pair": "Split.isolated Split.both_real Split.conjugate_pair",
    "SplitHeat": "Split.times Split.sides",
    "Splitting": "Split.rates Split.real_splitting",
    "Ray": "Split.rev_eval Split.clear_ray",
    "TopPair": "Split.top_of_across Split.rightmost_split",
    "Jumps": "Census.cut_jump Census.flat Census.balance",
    "Switch": "Census.flag_jump",
    "ColdSigns": "Census.cold_sturm",
    "Family": "Census.W_heat Census.W_diff Census.in_roots Census.val_cont",
    "Scale": "Census.scale Census.scale_card Census.flag_bot Census.flag_top",
    "ColdEnd": "Census.cold_origin Census.cold_pos Census.cold_flag",
    "Sturm": "Census.inter_step Census.herm_simple Census.herm_neg",
    "Endpoints": "Census.cold_neg Census.cold_card Census.herm_pos",
    "Persist": "Census.persist",
    "Confine": "Census.confine Census.cover",
    "Boxes": "Census.boxes Census.boxes_card",
    "Stable": "Census.stable Census.stable_all",
    "Events": "Census.finite_heats Census.real_criterion Census.origin_event",
    "Far": "Census.far Census.far_ends",
    "Outside": "Census.near_regular Census.central",
    "DropPair": "Census.add_pair Census.event_sides",
    "Conservation": "Census.score_flat Census.conservation Census.total Census.negative",
    "HeatCensus": "Census.heat_census Census.running",
}


def require(ok, info):
    if not ok:
        raise RuntimeError(info)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean", type=Path, required=True, help="Direct Lean binary, not an installer")
    ap.add_argument("--packages", type=Path, required=True, help="Directory of prebuilt Lake packages")
    ap.add_argument("--heat-only", action="store_true", help="Stop after the heat theorem")
    args = ap.parse_args()
    lean = args.lean.resolve(strict=True)
    packages = args.packages.resolve(strict=True)
    libs = [(packages/name/".lake/build/lib/lean").resolve(strict=True) for name in LIBS]
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    flags = 0
    if os.name == "nt":
        flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS | subprocess.CREATE_NO_WINDOW
    elif hasattr(os, "nice"):
        os.nice(5)
    sys.stdout.reconfigure(encoding="utf-8")

    with tempfile.TemporaryDirectory(prefix="airy-lean-") as td:
        tmp = Path(td)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [tmp, *libs]))

        def run(cmd, seconds=60):
            job = subprocess.run(cmd, cwd=tmp, env=env, creationflags=flags,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 timeout=seconds, encoding="utf-8")
            if job.returncode:
                print(job.stdout, flush=True)
                raise RuntimeError("Check failed: " + str(cmd[-1]))
            return job.stdout.strip()

        version = run([lean, "--version"])
        require("version 4.34.0-rc2," in version, version)
        print(version)
        rev = run(["git", "-C", packages/"mathlib", "rev-parse", "HEAD"])
        require(rev == MATHLIB, "Unexpected mathlib HEAD")
        print("Mathlib", rev)
        for name, digest in A7.items():
            require(sha(ROOT/name) == digest, "A7 source changed: " + name)

        def compile_stage(stage):
            for module in stage:
                source = ROOT/(module+".lean")
                text = source.read_text(encoding="utf-8")
                require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", text),
                        "Unexpected source marker: "+module)
                shutil.copyfile(source, tmp/source.name)

            for module, names in stage.items():
                source = module+".lean"
                print("Checking", source, sha(tmp/source), flush=True)
                log = run([lean, "-j1", "-M", "3400", "-T", "2500000",
                           "-o", module+".olean", source], seconds=600)
                print(log, flush=True)
                require(not re.search(r"warning:|error:|sorryAx", log), "Unexpected diagnostic: "+module)
                for name in names.split():
                    expected = ("'CubicAppell." + name + "' depends on axioms: "
                                "[propext, Classical.choice, Quot.sound]")
                    require(expected in log.splitlines(), "Missing or changed axiom report: "+name)

        compile_stage(REPORTS)
        modules = len(REPORTS)
        reports = sum(len(names.split()) for names in REPORTS.values())
        print(f"Heat verified: {modules} sources; {reports} reports.", flush=True)
        if not args.heat_only:
            power = json.loads((ROOT/"power.json").read_text(encoding="utf-8"))
            require(power and not set(REPORTS).intersection(power), "Power module overlap")
            for name in power:
                require(re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", name), "Invalid module name")
            require("Census.power_census" in power["PowerCensus"].split(), "No power census")
            compile_stage(power)
            modules += len(power)
            reports += sum(len(names.split()) for names in power.values())
            require((modules, reports) == (60, 144), "A7 report mismatch")
            require({s+".lean" for s in [*REPORTS, *power]} == set(A7), "A7 inventory")
            print("A7 verified: 60 sources; 144 reports.", flush=True)
            extra = json.loads((ROOT/"transfer.json").read_text(encoding="utf-8"))
            for name in extra:
                require(re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", name), "Invalid module name")
                require(name+".lean" not in A7, "Duplicate module")
            names = {n for group in extra.values() for n in group.split()}
            require({"Transfer.power_operator","Transfer.heat_operator","Transfer.power_split"} <= names,
                    "Missing main report")
            compile_stage(extra)
            modules += len(extra)
            reports += sum(len(v.split()) for v in extra.values())
            require(len(list(ROOT.glob("*.lean"))) == modules, "Unexpected source count")
        print(f"PASS: {modules} sources; {reports} expected axiom reports. Precompiled dependencies trusted.")


if __name__ == "__main__":
    main()
