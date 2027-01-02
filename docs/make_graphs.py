"""Writes docs/dependency-graphs.md and docs/subgraphs.md.

Run from the repository root after `lake build` in QTSLib:  python3 docs/make_graphs.py

The subgraphs come from Lean itself (docs/dependencies.lean), so every arrow is a real dependency.
The overviews are written by hand below; the script stops if one names a theorem that does not exist.
"""
import pathlib, re, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent


def load():
    with tempfile.TemporaryDirectory() as d:
        src = pathlib.Path(d, "deps.lean")
        out = pathlib.Path(d, "dependencies.txt")
        code = (ROOT / "docs/dependencies.lean").read_text()
        src.write_text("import QTS\n" + code.replace('"dependencies.txt"', f'"{out}"'))
        subprocess.run(["lake", "env", "lean", str(src)], cwd=ROOT / "QTSLib", check=True)
        text = out.read_text()
    short = lambda n: n.removeprefix("QTS.")
    graph = {}
    for line in text.splitlines():
        kind, name, deps, facts = line.split("|")
        graph[short(name)] = (kind, sorted({short(x) for x in deps.split()}), sorted(facts.split()))
    return graph


G = load()

# ---------------------------------------------------------------- drawing

STYLE = """  classDef proved fill:#1a7f37,stroke:#0f5323,color:#ffffff
  classDef assumed fill:#f2c14e,stroke:#8a6100,color:#1f1f1f
  classDef measured fill:#2f6fd0,stroke:#1b4380,color:#ffffff
  classDef open fill:#c93c37,stroke:#7d1f1b,color:#ffffff
  classDef definition fill:#d8dee4,stroke:#57606a,color:#1f1f1f
  classDef base fill:#6e4fb5,stroke:#402a75,color:#ffffff"""

SHAPE = {"proved": '["{}"]', "assumed": '(["{}"])', "measured": '[/"{}"/]', "open": '{{{{"{}"}}}}',
         "definition": '("{}")', "base": '[("{}")]'}


def draw(nodes, edges, direction="BT"):
    """nodes: id -> (class, label); edges: (from, to) or (from, to, 'dashed')."""
    ids = {n: f"n{i}" for i, n in enumerate(nodes)}
    out = ["```mermaid", f"flowchart {direction}"]
    for n, (cls, label) in nodes.items():
        out.append(f"  {ids[n]}{SHAPE[cls].format(label)}:::{cls}")
    for e in edges:
        out.append(f"  {ids[e[0]]} {'-.->' if len(e) > 2 else '-->'} {ids[e[1]]}")
    return "\n".join(out + [STYLE, "```"])


def overview(spec, edges):
    nodes = {}
    for key, (cls, label, *thm) in spec.items():
        for t in thm:
            if G.get(t, ("",))[0] != "theorem":
                sys.exit(f"{t} is not a theorem")
        if cls == "proved" and not thm:
            sys.exit(f"{key} is marked proved but names no theorem")
        nodes[key] = (cls, "<br/>".join([label, *(f"<i>{t}</i>" for t in thm)]))
    return draw(nodes, edges)


# Mathlib names that only tell Lean which structure a type carries
PLUMBING = re.compile(r"(^|\.)(inst|_|to[A-Z])|congr_simp$|^Is[A-Z]|Space|Topolog|Continuous(Add|Mul|SMul|Sub|Neg)")


def below(top):
    seen, todo = set(), [top]
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo += [d for d in G[n][1] if d in G]
    return seen


def subgraph(top):
    """Everything `top` rests on, without arrows that longer paths already imply."""
    names = below(top)
    reach = {n: below(n) - {n} for n in names}
    nodes, edges = {}, []
    for n in sorted(names, key=lambda n: (len(reach[n]), n)):
        nodes[n] = ("proved" if G[n][0] == "theorem" else "definition", n)
    for n in nodes:
        deps = [d for d in G[n][1] if d in names and d != n]
        edges += [(d, n) for d in deps if not any(d in reach[e] for e in deps if e != d)]
    extra, arrows = {}, []
    for n in nodes:
        kind, deps, facts = G[n]
        if kind != "theorem":
            continue
        named = [f for f in facts if not PLUMBING.search(f)]
        if named:
            extra[f"facts:{n}"] = ("base", "<br/>".join(named[:6] + ([f"and {len(named) - 6} more"] if len(named) > 6 else [])))
            arrows += [("axioms", f"facts:{n}"), (f"facts:{n}", n)]
        elif not any(G[d][0] == "theorem" for d in deps if d in G):
            extra["algebra"] = ("base", "Algebra and logic<br/>(Mathlib)")
            arrows += [("algebra", n)]
    if "algebra" in extra:
        arrows.append(("axioms", "algebra"))
    extra["axioms"] = ("base", "Lean's three axioms<br/>propext, Classical.choice, Quot.sound")
    return draw({**extra, **nodes}, arrows + edges), sum(c == "proved" for c, _ in nodes.values())


# ---------------------------------------------------------------- overviews

P, A, M, O = "proved", "assumed", "measured", "open"

gravity = overview({
    "braced": (A, "The truss is braced into triangles;<br/>each cell is flat inside"),
    "fit": (A, "Energy is stored only where<br/>members do not fit"),
    "cycle": (A, "A closed cycle<br/>gives no free work"),
    "null": (A, "Gravity and light share<br/>the same 45° members"),
    "quad": (A, "Struts store energy quadratically;<br/>mass loads them with strength 4πG"),
    "tensor": (P, "1. Strut lengths are a tensor", "lengths_fix_tensor"),
    "label": (P, "2. Relabelling changes nothing", "blind_iff_misfit"),
    "energy": (P, "3. There is an energy", "no_free_work_iff", "energy_exists"),
    "geometry": (P, "Gravity has one geometry", "one_geometry"),
    "speed": (P, "4. One speed, that of light:<br/>Einstein's linear equations", "light_fixes_gravity"),
    "conserved": (P, "Matter must be conserved", "source_conserved"),
    "poisson": (P, "Poisson's law on the truss", "poisson_from_energy"),
    "newton": (P, "Newton's gravity solves them", "newton_from_einstein"),
    "light": (P, "Light feels twice the pull", "light_feels_double"),
    "G": (M, "Strength of gravity G"),
    "gr": (O, "Full general relativity:<br/>published studies of triangulated space<br/>find it, not yet proved here"),
}, [("braced", "tensor"), ("fit", "label"), ("cycle", "energy"), ("tensor", "geometry"), ("label", "geometry"),
    ("energy", "geometry"), ("geometry", "speed"), ("null", "speed"), ("speed", "conserved"), ("speed", "newton"),
    ("quad", "poisson"), ("poisson", "newton", 1), ("newton", "light"), ("G", "newton"),
    ("conserved", "gr"), ("light", "gr", 1)])

four = {
    "1. Small changes of strut lengths form a tensor field (§77)": (overview({
        "tri": (A, "Diagonals split every cell<br/>into triangles"),
        "flat": (A, "Each cell is flat inside"),
        "ax": (P, "Axis struts give the diagonal entries", "stretch_axis"),
        "br": (P, "Diagonals give the rest", "stretch_brace"),
        "fix": (P, "Lengths and tensor are<br/>the same information", "lengths_fix_tensor"),
        "no": (P, "Without diagonals a cell shears<br/>and no strut notices", "unbraced_shears"),
    }, [("flat", "ax"), ("flat", "br"), ("tri", "br"), ("ax", "fix"), ("br", "fix"), ("ax", "no")]),
        "**Solved** for a truss with diagonals. It fails without them."),
    "2. Relabelling nodes changes nothing physical (§78)": (overview({
        "mis": (A, "Energy is stored only where<br/>members do not fit"),
        "con": (M, "Energy and momentum<br/>of matter are conserved"),
        "mv": (P, "Moving nodes changes lengths<br/>in the relabelling pattern", "moving_nodes"),
        "nm": (P, "and leaves no misfit", "moving_nodes_no_misfit"),
        "cv": (P, "No misfit means nodes<br/>were only moved", "no_misfit_is_moving"),
        "iff": (P, "Ignoring relabelling is the same as<br/>responding to misfit alone", "blind_iff_misfit"),
        "bc": (P, "For a rule from an energy, it is also<br/>the same as conserving matter", "blind_iff_conserved"),
        "res": (P, "Gravity's range has no limit", "gravity_unlimited_range"),
    }, [("mv", "nm", 1), ("nm", "iff"), ("cv", "iff"), ("mis", "iff"), ("con", "bc"), ("iff", "res", 1), ("bc", "res", 1)]),
        "**Traced to either of two statements:** energy sits only in misfit, or matter is conserved."),
    "3. The rule comes from an energy (§79)": (overview({
        "lin": (A, "Response is proportional<br/>to small changes"),
        "cyc": (A, "A slow closed cycle<br/>gives no free work"),
        "w": (P, "Work along a straight path", "work_eq"),
        "t": (P, "Work round a triangle", "work_triangle"),
        "iff": (P, "No free work is the same as<br/>a symmetric response", "no_free_work_iff"),
        "e": (P, "An energy exists", "energy_exists"),
        "g": (P, "Einstein's linear equations", "einstein_no_free_work"),
    }, [("lin", "w"), ("w", "t"), ("w", "iff"), ("t", "iff"), ("cyc", "iff"), ("iff", "e"), ("t", "g")]),
        "**Solved** from the absence of perpetual motion."),
    "4. Space and time directions share one speed (§80–§82)": (overview({
        "any": (A, "Any rule with two differences,<br/>every direction free"),
        "null": (A, "Gravity and light share<br/>the same 45° members"),
        "b3": (P, "Relabelling, spelled out", "TrussRule.blind3"),
        "alt": (P, "The rule sees only volumes", "TrussRule.push_eq_alt"),
        "vol": (P, "Four volumes are enough", "volumes_suffice"),
        "one": (P, "One geometry", "one_geometry"),
        "sp": (P, "Within space all directions are equal,<br/>however the diagonals run", "space_is_even"),
        "cube": (P, "Cube symmetry leaves one speed", "cube_geometry"),
        "diag": (P, "Time-space diagonals are<br/>45° members", "diagonal_is_light"),
        "lg": (P, "45° members make it light's geometry", "light_fixes_geometry"),
        "fin": (P, "Gravity moves at the speed of light", "light_fixes_gravity"),
        "gw": (P, "Gravity waves follow light's wave rule", "gravity_wave_rule"),
        "obs": (M, "GW170817: speeds agree<br/>to about 10⁻¹⁵"),
        "far": (P, "Distance measures speeds<br/>but does not equalise them", "speed_from_arrival", "size_shows_difference"),
    }, [("any", "b3"), ("b3", "alt"), ("alt", "one"), ("vol", "one"), ("one", "sp"), ("one", "cube"), ("one", "fin"),
        ("null", "fin"), ("diag", "lg", 1), ("lg", "fin", 1), ("fin", "gw", 1), ("far", "obs"), ("gw", "obs", 1)]),
        "**Solved** if gravity and light share the same 45° members. Their equal speed is then a prediction, and it agrees with observation."),
    "Why three dimensions let you escape (§87–§89)": (overview({
        "weak": (A, "Weak gravity, one mass at rest,<br/>potential zero at the edge"),
        "self": (P, "The truss answers alike<br/>in both directions", "lap_selfadjoint"),
        "walk": (P, "A walker's chance of finding the mass<br/>is an average over neighbours", "homing_hop"),
        "chance": (P, "Gravity is that chance", "well_exists"),
        "well": (P, "Depth × struts × chance of<br/>getting lost = 4πGM", "well_depth"),
        "react": (P, "Action equals reaction<br/>for masses at rest", "action_reaction"),
        "lost": (P, "You can escape exactly when<br/>a walker can get lost", "escape_iff_lost"),
        "share": (P, "Water on a corner of 3D space<br/>spreads evenly over each level", "level_step"),
        "two": (P, "Its cost is at most<br/>1 + 1/3 + 1/6 + … = 2", "water_cost", "triangular_sum"),
        "corner": (P, "One corner of 3D space<br/>sets you free", "corner_frees"),
        "layers": (P, "Layers deepen a well", "layers_deepen"),
        "flat": (P, "Flat space is a trap", "flat_traps"),
    }, [("weak", "chance"), ("walk", "chance"), ("weak", "well"), ("self", "well"), ("walk", "well"), ("self", "react"),
        ("weak", "react"), ("well", "lost"), ("share", "corner"), ("two", "corner"), ("self", "layers"), ("layers", "flat"),
        ("corner", "lost", 1), ("flat", "lost", 1)]),
        "**Proved** for a truss of any shape, in weak gravity. The mathematics is classical; the reading as gravity is ours."),
    "The hidden symmetry (§91, §92)": (overview({
        "node": (A, "Nodes at whole-number points,<br/>one tick per strut length"),
        "keep": (P, "A boost keeps every interval", "boost_interval"),
        "onto": (P, "It carries nodes to nodes", "boost_bijective"),
        "fast": (P, "Repeated, it nears<br/>the speed of light", "no_fastest_boost"),
        "few": (P, "Finitely many struts<br/>pick a frame", "struts_pick_a_frame"),
        "rule": (P, "So does every rule with<br/>finitely many terms", "finite_rule_picks_a_frame"),
        "fade": (P, "So do infinitely many struts<br/>that fade with distance", "fading_rule_picks_a_frame"),
        "ans": (O, "Answer to §76: another kind of rule,<br/>or a frame that stays hidden"),
    }, [("node", "keep"), ("node", "onto"), ("keep", "fast"), ("onto", "few"), ("few", "rule"), ("few", "fade"), ("fade", "ans", 1), ("fast", "ans", 1)]),
        "**Proved** where the preferred frame comes from. Why nature shows none is still open."),
    "The price of negative energy (§93)": (overview({
        "zero": (A, "Every vibration holds ½ħω<br/>even at rest"),
        "aver": (A, "Mean values are averages<br/>over positions"),
        "est": (A, "A wormhole wants<br/>c⁴r/G of it (§6)"),
        "cas": (P, "A gap between walls<br/>has negative energy", "casimir_negative"),
        "gap": (P, "But never below a floor,<br/>however narrow", "gap_floor"),
        "node": (P, "Each node has a floor too", "node_floor"),
        "debt": (P, "The rest of the truss pays", "debt_is_covered"),
        "kick": (P, "One node gives up at most<br/>force² ÷ twice its stiffness", "kick_floor"),
        "news": (P, "The gain is set by how good<br/>the news is", "news_price", "no_news_no_gain"),
        "strut": (P, "A strut is free exactly when<br/>its ends always agree", "free_strut_iff"),
        "bill": (P, "One Planck node for each<br/>Planck length of radius", "wormhole_bill"),
        "how": (O, "A way to bring nodes<br/>to the floor, and keep them there"),
    }, [("zero", "cas"), ("cas", "gap"), ("aver", "kick"), ("kick", "news"), ("aver", "strut"), ("est", "bill"),
        ("node", "bill", 1), ("bill", "how", 1), ("strut", "how", 1), ("debt", "how", 1)]),
        "**Proved** what negative energy costs on a truss. Nothing here makes it cheap."),
    "Time (§94)": (overview({
        "int": (A, "The interval t² − x²"),
        "obs": (A, "Observers slower<br/>than light"),
        "tick": (A, "Time moves in ticks"),
        "loop": (A, "No loops in time"),
        "turn": (P, "Time is light<br/>changing direction", "time_is_turning"),
        "none": (P, "No turn, no time", "no_turn_no_time"),
        "slow": (P, "Moving clocks run slow", "moving_clock_slow"),
        "twin": (P, "The straight path is<br/>the longest in time", "twins", "traveller_younger"),
        "wave": (P, "Matter is a clock", "matter_counts_time"),
        "beat": (P, "No beat is faster<br/>than two ticks", "fastest_beat"),
        "well": (P, "Lower clocks run slow", "lower_clock_slow"),
        "before": (P, "Before means<br/>light can get there", "before_iff_light_steps"),
        "now": (P, "Now is not shared", "same_time_for_someone"),
        "first": (P, "A finite truss<br/>has a first moment", "first_moment"),
        "ret": (P, "Finite time comes round again<br/>exactly when nothing is forgotten", "returns_iff_remembers"),
        "arrow": (P, "A lasting arrow<br/>needs forgetting", "arrow_needs_forgetting"),
        "why": (O, "Why there is time at all,<br/>and why it began so orderly"),
    }, [("int", "turn"), ("turn", "none"), ("int", "slow"), ("int", "twin"), ("int", "wave"), ("tick", "beat"),
        ("tick", "well", 1), ("obs", "before"), ("int", "before", 1), ("obs", "now"), ("loop", "first"), ("tick", "ret", 1),
        ("ret", "arrow"), ("arrow", "why", 1), ("first", "why", 1)]),
        "**Proved** what each part of time follows from. That there are ticks at all is put in."),
    "Time travel (§95)": (overview({
        "sr": (A, "Special relativity"),
        "fin": (A, "Finitely many states,<br/>one rule round the loop"),
        "rule": (A, "The rule of matter"),
        "fut": (P, "The future is open", "future_is_open"),
        "reply": (P, "Faster than light for all:<br/>the answer comes first", "any_faster_than_light_breaks_time"),
        "one": (P, "One count of ticks:<br/>no time machine", "one_tick_count_no_loop"),
        "choice": (P, "A loop leaves no choice", "free_choice_needs_no_loop"),
        "avg": (P, "One history<br/>on average", "one_history_on_average"),
        "par": (P, "About 37% of loops<br/>are paradoxes", "count_paradoxes", "share_of_paradoxes"),
        "heal": (P, "Chance heals every loop", "chance_heals_loops"),
        "mem": (P, "Memory breaks loops", "memory_breaks_loops"),
        "beat": (P, "A loop keeps<br/>whole beats", "loop_keeps_whole_beats"),
        "two": (P, "Two clocks<br/>close the door", "two_clocks_close_the_door"),
        "heavy": (P, "Heavy clocks gain", "heavy_clock_gains"),
        "ex": (O, "Does any loop in time exist?"),
    }, [("sr", "fut"), ("sr", "reply"), ("fin", "choice"), ("fin", "avg"), ("fin", "par"), ("fin", "heal"),
        ("rule", "beat"), ("beat", "two"), ("rule", "heavy"), ("mem", "ex", 1), ("two", "ex", 1), ("one", "ex", 1)]),
        "**Proved** what a loop in time would demand. Nothing here shows that one exists."),
    "Minds and memory (§96)": (overview({
        "sig": (A, "Signals have a top speed"),
        "st": (A, "A mind has finitely many<br/>states and a rule"),
        "wide": (P, "A moment has width", "moment_has_width", "meeting_point"),
        "for": (P, "Remembering costs forgetting", "remembering_forgets"),
        "arr": (P, "Memory makes an arrow", "memory_makes_an_arrow"),
        "self": (P, "No mind holds itself", "no_complete_self_portrait"),
        "fore": (P, "A forecast can be broken", "forecast_can_be_broken", "forecast_is_a_loop"),
        "feel": (O, "Why does it feel like<br/>something to be someone?"),
    }, [("sig", "wide"), ("st", "for"), ("for", "arr"), ("wide", "feel", 1), ("arr", "feel", 1), ("self", "feel", 1)]),
        "**Proved** what any mind made of parts must obey. Consciousness itself stays open."),
    "Crystal stars (§90)": (overview({
        "ring": (A, "Nuclei on a ring,<br/>at a given density"),
        "fix": (A, "Tunnelling at a<br/>fixed decay length"),
        "data": (M, "Densities, temperatures,<br/>freezing near Γ = 175"),
        "jen": (P, "For a convex law only even<br/>spacing has the least total", "only_even_is_least"),
        "rep": (P, "Cold nuclei form a crystal", "repulsion_makes_crystals"),
        "tun": (P, "The perfect crystal<br/>fuses least", "crystal_fuses_least"),
        "sun": (P, "The Sun is not a crystal", "sun_is_not_crystal"),
        "wd": (P, "Old white dwarfs are", "old_dwarf_is_crystal"),
        "gam": (P, "Hot gas has one best energy,<br/>and more heat helps", "gamow_peak", "hotter_fuses_faster"),
    }, [("ring", "jen"), ("jen", "rep"), ("jen", "tun"), ("fix", "tun"), ("data", "sun"), ("data", "wd"), ("rep", "wd", 1),
        ("gam", "sun", 1)]),
        "**Proved**, as ordinary physics. It does not test QTS."),
    "Matter falls (§86)": (overview({
        "felt": (A, "Matter runs its wave rule<br/>on stretched struts"),
        "ray": (A, "Wide packets follow<br/>the ray rule"),
        "ticks": (P, "Around a mass at rest only the<br/>tick struts and cells change", "newton_stretch"),
        "push": (P, "The push is the slope<br/>of the potential, exactly", "gravity_pushes"),
        "tone": (P, "The tone of a wave<br/>in a potential", "tone_solves"),
        "exist": (P, "Falling packets exist", "packet_exists"),
        "fall": (P, "One law of falling", "fall_law"),
        "rest": (P, "Matter at rest falls,<br/>mass nearly drops out", "rest_matter_falls", "nearly_alike"),
        "light": (P, "Light falls twice as much", "light_falls_double"),
        "one": (O, "One energy for both directions,<br/>for moving matter too"),
    }, [("felt", "ticks"), ("ticks", "push"), ("ticks", "tone"), ("tone", "fall", 1), ("ray", "fall"), ("ray", "exist"),
        ("exist", "fall", 1), ("fall", "rest"), ("fall", "light"), ("push", "one", 1)]),
        "**Proved** for weak gravity at rest, from the two assumptions at the bottom."),
    "Matter makes gravity (§85)": (overview({
        "wave": (A, "Matter follows the wave rule"),
        "couple": (A, "Gravity couples to energy<br/>and momentum, and nothing else"),
        "stress": (P, "Energy and momentum are<br/>conserved exactly", "matter_conserved"),
        "plane": (P, "A plane wave has no negative energy,<br/>and momentum along its motion", "matter_plane_wave", "plane_wave_energy"),
        "relabel": (P, "Moving nodes changes<br/>no curvature", "relabelling_invisible"),
        "bend": (P, "Gravity's rule is conserved<br/>whatever the lengths do", "bend_conserved"),
        "only": (P, "Only conserved sources<br/>are possible", "only_conserved_sources"),
        "newton": (P, "Newton's law on the struts", "newton_on_truss"),
        "pull": (P, "The energy of matter<br/>at rest is what pulls", "energy_attracts"),
        "back": (P, "Gravity acts back:<br/>matter falls (§86)", "rest_matter_falls"),
        "self": (O, "Gravity's own energy"),
    }, [("wave", "stress"), ("stress", "plane", 1), ("bend", "only"), ("stress", "pull", 1), ("only", "pull", 1),
        ("newton", "pull"), ("couple", "pull"), ("relabel", "bend", 1), ("pull", "back", 1), ("pull", "self", 1)]),
        "**Proved** on a cubic truss in three dimensions, for weak gravity. Only the time part is compared with Newton's law."),
    "Electric and magnetic fields (§84)": (overview({
        "a": (A, "Each strut carries one number"),
        "eq": (A, "The flow of the field out of a node<br/>is the current there"),
        "comm": (P, "Differences in two directions<br/>can be taken in either order", "ahead_comm"),
        "mono": (P, "Faraday's law,<br/>no magnetic charge", "no_monopoles"),
        "gauge": (P, "Some changes of the strut numbers<br/>change no field", "gauge_invisible"),
        "charge": (P, "Charge is conserved", "charge_conserved"),
        "wave": (P, "In empty space each part follows<br/>the wave rule of light", "light_is_maxwell"),
        "photon": (O, "Photons: the quantum version"),
        "alpha": (O, "Strength of electric charge"),
    }, [("a", "mono"), ("comm", "mono"), ("comm", "gauge"), ("a", "gauge"), ("eq", "charge"), ("a", "charge"), ("eq", "wave"),
        ("gauge", "wave", 1), ("wave", "photon", 1), ("charge", "alpha", 1)]),
        "**Proved** on a cubic truss in three dimensions. This is standard lattice gauge theory, checked in Lean."),
    "45° members and light (§82)": (overview({
        "d": (A, "Differences are handed on unchanged<br/>along 45° members, on one line"),
        "r": (P, "That is the massless wave rule", "light_from_diagonals"),
        "k": (P, "The pattern keeps its shape,<br/>one strut per tick", "light_keeps_shape"),
        "s": (P, "A source makes light, which runs out<br/>along the 45° lines", "light_made_by_source", "light_is_sum_of_sources"),
        "m": (P, "A mass spoils it", "mass_breaks_light"),
        "three": (O, "The same in three dimensions,<br/>where the cubic pattern lags"),
    }, [("d", "r"), ("r", "k"), ("r", "s"), ("r", "m", 1), ("k", "three", 1)]),
        "**Proved on one line of struts.** In three dimensions light on the cubic pattern lags slightly (§68)."),
}

constants = overview({
    "rules": (A, "The rules of QTS:<br/>strut energy, wave rule, 4πG loading"),
    "area": (A, "Horizon area comes in units of a²,<br/>and the unit is the Planck area"),
    "same": (P, "Same struts and field fit any G", "same_truss_any_gravity"),
    "noG": (P, "No formula in struts and field gives G", "no_formula_for_gravity"),
    "mass": (P, "Every mass ratio is allowed", "any_mass_ratio"),
    "vac": (P, "Constant vacuum energy is never felt<br/>by the field", "vacuum_energy_unfelt", "vacuum_energy_unfelt_motion"),
    "link": (P, "Strut length fixes G, and G fixes it", "gravity_from_strut"),
    "a": (M, "Strut length, or G"),
    "m": (M, "Particle masses"),
    "L": (M, "Dark energy"),
    "new": (O, "A further rule that picks the values"),
    "pred": (O, "Masses, G and dark energy<br/>predicted rather than measured"),
}, [("rules", "same"), ("same", "noG"), ("rules", "mass"), ("rules", "vac"), ("area", "link"),
    ("a", "link"), ("noG", "a"), ("mass", "m"), ("vac", "L"), ("link", "new"), ("m", "new"), ("L", "new"),
    ("new", "pred")])

truss = overview({
    "cubic": (A, "Space is a cubic truss;<br/>light follows the wave rule with ticks"),
    "cos": (P, "Cosine lies between two Taylor sums", "cos_between"),
    "lag": (P, "Lag of light with an error bound", "strut_lag", "energy_lag"),
    "visible": (P, "For a given strut length<br/>the lag must show", "lag_is_visible"),
    "bound": (P, "Light on time bounds the strut length", "lag_bounds_spacing"),
    "pass": (P, "Short enough struts pass any test", "short_struts_pass"),
    "even": (P, "The pattern of struts sets<br/>how lag varies over the sky", "even_lag_iff"),
    "planck": (A, "Struts have the Planck length"),
    "obs": (M, "Measurements so far:<br/>no lag seen, none reach Planck struts"),
    "test": (O, "A test that reaches Planck struts:<br/>protons above 5 × 10¹⁹ eV,<br/>or neutral pions in air showers"),
    "verdict": (O, "Is space a truss?"),
}, [("cos", "lag"), ("cubic", "lag"), ("lag", "visible"), ("visible", "bound"), ("lag", "pass"),
    ("lag", "even"), ("bound", "obs"), ("planck", "test"), ("visible", "test"), ("even", "test"),
    ("obs", "verdict"), ("test", "verdict"), ("pass", "verdict")])

tracks = {
    "1. Can a classical truss explain entanglement?": overview({
        "local": (A, "Nodes hold definite states<br/>and change by a local rule"),
        "free": (A, "Switch settings are independent<br/>of the starting state"),
        "sl": (P, "News travels one strut per tick", "speed_limit"),
        "ch": (P, "Shared plans give at most 2", "chsh_classical"),
        "bell": (P, "Such a truss gives at most 2", "classical_truss_bell"),
        "exp": (M, "Experiments exceed 2"),
        "esc": (P, "So a switch is in reach, or states<br/>are not definite", "bell_escape"),
        "q": (P, "Quantum theory reaches 2√2", "chsh_quantum"),
    }, [("local", "sl"), ("sl", "bell"), ("free", "ch"), ("ch", "bell"), ("bell", "esc"), ("exp", "esc"), ("q", "esc", 1)]),
    "2. The lag of light": overview({
        "rule": (A, "Wave rule with ticks"),
        "cos": (P, "Cosine between Taylor sums", "cos_between"),
        "any": (P, "Any strut pattern: χ = Σwp⁴ − λ", "strut_lag"),
        "cub": (P, "Cubic truss: χ = Σn⁴ − λ,<br/>error at most λκ⁶/30", "cubic_lag"),
        "en": (P, "E² = k²(1 − χ(ka)²/12)<br/>within k²(ka)⁴/30", "energy_lag"),
    }, [("rule", "any"), ("cos", "any"), ("any", "cub"), ("cub", "en")]),
    "3. Strut patterns that slow light equally in every direction": overview({
        "fam": (A, "Axis struts plus face-diagonal struts"),
        "iff": (P, "Equal lag exactly when axis struts<br/>weigh twice the diagonals", "even_lag_iff"),
        "cub": (P, "The cubic truss never does", "cubic_uneven"),
        "val": (P, "Then χ = 1 − λ everywhere", "even_lag"),
        "stay": (P, "Stability keeps χ at least 1/4", "even_still_lags"),
    }, [("fam", "iff"), ("iff", "cub"), ("iff", "val"), ("val", "stay", 1)]),
    "4. Extra particle species": overview({
        "axis": (A, "Matter rule built axis by axis,<br/>real, continuous, repeating every 2π"),
        "two": (P, "A second species on each axis", "second_species"),
        "eight": (P, "At least eight in three dimensions", "eight_species"),
        "no": (P, "None matches the wave rule exactly", "no_exact_match"),
        "full": (O, "Rules that mix directions<br/>(Nielsen and Ninomiya's theorem)"),
    }, [("axis", "two"), ("two", "eight"), ("two", "no"), ("eight", "full")]),
    "5. Waves through a rough truss": overview({
        "one": (A, "A chain with one heavier node"),
        "sol": (P, "Exact wave", "defect_wave"),
        "share": (P, "Share reflected", "reflected_share"),
        "small": (P, "At most ε²tan²(κ/2)", "reflected_small"),
        "sum": (P, "Nothing is lost", "shares_add_up"),
        "three": (O, "Many uneven nodes<br/>in three dimensions"),
    }, [("one", "sol"), ("sol", "share", 1), ("share", "small"), ("share", "sum"), ("small", "three")]),
    "6. Momentum": overview({
        "ring": (A, "A ring of struts,<br/>smooth time"),
        "rate": (P, "Uneven struts change momentum", "momentum_rate"),
        "iff": (P, "Conserved exactly when<br/>all struts are equal", "momentum_iff_even"),
    }, [("ring", "rate"), ("rate", "iff", 1)]),
    "7. Everyday effects of a preferred frame": overview({
        "mf": (A, "Mean-field rule<br/>for a stiffened strut"),
        "jit": (P, "Zero-point jitter is 2/π<br/>at any strut length", "jitter_any_spacing"),
        "tune": (P, "Equal speeds need<br/>equal couplings", "tuning"),
        "sym": (O, "A reason why all matter and light<br/>share one coupling"),
    }, [("jit", "tune"), ("mf", "tune"), ("tune", "sym")]),
}

LEGEND = ("Green boxes are proved, with the theorem name in italics. Yellow are assumed, blue are measured and "
          "red are open. Arrows run upwards and show the line of argument; dotted ones are looser links. The "
          "subgraphs show exactly what each proof uses.")

TOPS = {
    "General relativity": ["einstein_forced", "source_conserved", "newton_from_einstein", "poisson_from_energy",
        "matter_conserved", "only_conserved_sources", "energy_attracts", "gravity_pushes", "fall_law",
        "well_depth", "action_reaction", "corner_frees", "flat_traps"],
    "Full gravity": ["FullGravity." + n for n in ("full_gravity", "schlafli_truss", "every_truss_exists",
        "tip_is_finite", "einstein_from_light", "eight_are_not_enough")],
    "Time, smooth space and the action": ["SpacetimeGravity.full_gravity_in_time", "SpacetimeGravity.boosts_close",
        "SpacetimeGravity.sliced_truss_exists", "SmoothLimit.full_einstein", "SmoothLimit.tidal_curved",
        "Histories.gravity_over_histories", "Histories.others_cancel"],
    "Built on the smooth limit": ["SmoothLimit.FallingFrames.full_einstein_everywhere",
        "SpacetimeGravity.FlatSpace.flat_truss_has_no_curvature", "NearFlat.near_flat_law_in_time",
        "NearFlat.moving_nodes_invisible", "SmoothLimit.HolesAndCosmos.friedmann_iff_einstein",
        "SmoothLimit.HolesAndCosmos.birkhoff", "Histories.StationaryCounts.many_average_law",
        "HandsCancel.two_band_no_go"],
    "Six bodies": ["SixBodies.one_future", "SixBodies.momentum_kept", "SixBodies.hexagon_turns",
        "SixBodies.hexagon_can_turn"],
    "Edge computing and straight light": ["EdgeComputing.fewest_rounds", "EdgeComputing.cannot_count",
        "EdgeComputing.lossy_agree", "StraightLight.light_is_not_twisted"],
    "Red and blue shift": ["Shifts.doppler", "Shifts.motion_shift", "Shifts.shift_hides_who_moves", "Shifts.same_beat_everywhere",
        "Shifts.climbing_is_red", "Shifts.horizon_shift", "Shifts.stretch_shift"],
    "The hidden symmetry": ["no_fastest_boost", "finite_rule_picks_a_frame", "symmetric_rule_diverges"],
    "The price of negative energy": ["gap_floor", "news_price", "free_strut_iff", "wormhole_bill"],
    "The four assumptions behind weak gravity": [
        "lengths_fix_tensor", "blind_iff_misfit", "blind_iff_conserved", "einstein_no_free_work", "one_geometry",
        "energy_exists", "light_fixes_gravity", "gravity_wave_rule",
        "every_geometry", "geometry_unique"],
    "Light on the 45° members": ["light_from_diagonals", "light_keeps_shape", "light_is_sum_of_sources", "mass_breaks_light"],
    "Electric and magnetic fields": ["no_monopoles", "gauge_invisible", "charge_conserved", "light_is_maxwell"],
    "Free constants": ["no_formula_for_gravity", "any_mass_ratio", "vacuum_energy_unfelt_motion", "gravity_from_strut"],
    "Is space a truss?": ["lag_bounds_spacing", "short_struts_pass"],
    "Supporting results": ["bell_escape", "energy_lag", "even_lag", "eight_species", "no_exact_match",
                           "defect_wave", "shares_add_up", "momentum_iff_even", "tuning"],
}

DRILLED = {t for ts in TOPS.values() for t in ts}


def drill(graph):
    """Links from a graph to the subgraphs of the theorems named in it."""
    names = [t for t in dict.fromkeys(re.findall(r"<i>(.*?)</i>", graph)) if t in DRILLED]
    return "**Drill down:** " + " · ".join(f"[`{t}`](subgraphs.md#{t.lower().replace('.', '')})" for t in names) if names else ""


FOUR = "\n\n".join(f"### {t}\n\n{note}\n\n{g}\n\n{drill(g)}".rstrip() for t, (g, note) in four.items())

whole = overview({
    "strut": (A, "Space is a truss:<br/>nodes, struts and diagonals"),
    "tick": (A, "Time moves in ticks"),
    "fit": (A, "Energy sits only in misfit;<br/>closed cycles give no free work"),
    "energy": (A, "Struts store energy quadratically"),
    "same": (A, "Gravity and light share<br/>the same 45° members"),
    "tensor": (P, "Lengths are a tensor", "lengths_fix_tensor"),
    "geo": (P, "Gravity has one geometry", "one_geometry"),
    "wave": (P, "The wave rule", "stationary_iff_tick"),
    "light": (P, "On one line of struts, light<br/>runs along 45° members", "light_keeps_shape"),
    "made": (P, "Sources make light", "light_is_sum_of_sources"),
    "ein": (P, "Einstein's linear equations,<br/>at the speed of light", "light_fixes_gravity"),
    "newton": (P, "Newton's gravity", "newton_from_einstein"),
    "bend": (P, "Light bends twice as much", "light_feels_double"),
    "lag": (P, "Light lags in three dimensions", "energy_lag"),
    "cosmic": (P, "Cosmic-ray predictions", "remodelling_ticks"),
    "gw": (M, "Gravity and light equally fast:<br/>GW170817"),
    "regge": (P, "Full gravity on a truss<br/>(Regge's equations)", "FullGravity.full_gravity"),
    "time4": (P, "Full gravity on blocks<br/>with time", "SpacetimeGravity.full_gravity_in_time"),
    "point": (P, "Einstein's full equations,<br/>point by point", "SmoothLimit.full_einstein"),
    "hist": (A, "Every history counts<br/>(Feynman's rule)"),
    "stat": (P, "Regge's equation, summed<br/>over histories", "Histories.gravity_over_histories"),
    "gr": (O, "Whole solutions close in<br/>on Einstein's"),
    "em": (P, "Electric and magnetic fields", "light_is_maxwell"),
    "photon": (O, "Photons"),
    "const": (O, "Strength of gravity,<br/>masses, dark energy"),
}, [("strut", "tensor"), ("tensor", "geo"), ("fit", "geo"), ("geo", "ein"), ("same", "ein"), ("energy", "wave"),
    ("tick", "wave"), ("wave", "light"), ("wave", "lag"), ("light", "made"), ("lag", "cosmic"), ("ein", "gw"),
    ("ein", "newton"), ("newton", "bend"), ("strut", "regge"), ("regge", "time4"), ("time4", "gr", 1), ("ein", "point"), ("point", "gr", 1), ("hist", "stat"), ("stat", "time4", 1), ("wave", "em", 1), ("em", "photon", 1), ("newton", "const", 1)])

doc = f"""# Dependency graphs

What the hardest questions about QTS rest on, and how far the proofs go. {LEGEND}

[Subgraphs](subgraphs.md) follow each result down to its base: Mathlib facts and Lean's three axioms.

| Question | Answer so far |
|---|---|
| Does general relativity follow from the truss? | Its linear, weak-field equations do, and the four assumptions behind them are now [traced to simpler ones](#the-four-assumptions-behind-weak-gravity). The full, nonlinear equations are proved on the truss, in Regge's form (§98). With time in every block they hold too (§100). With short struts, the rule of §85 gives Einstein's full equations at every point (§101, §104). Black holes, the expanding universe and orbits follow from those (§107). That whole solutions close in on his is not proved here. |
| Can QTS predict particle masses, the strength of gravity and dark energy? | No. It is proved that the present rules fit other values equally well. One measured number links strut length and G. |
| Is space really a truss? | No proof can say. Any given strut length can be refuted by observation; no measurement so far reaches the Planck length. |

## Level 1: the whole theory in one picture

{whole}

{drill(whole)}

**Level 2** is the rest of this page: one graph per question. **Level 3** is the [subgraphs](subgraphs.md): each theorem down to Mathlib and Lean's axioms.

## General relativity from the truss (§69)

{gravity}

{drill(gravity)}

**Still needed.** Convergence of whole solutions. The nonlinear equations are proved on a truss in Regge's form ([`full_gravity`](subgraphs.md#fullgravityfull_gravity), §98), and with time in every block ([`full_gravity_in_time`](subgraphs.md#spacetimegravityfull_gravity_in_time), §100). With short struts, the rule of §85 gives Einstein's full equations at every point ([`full_einstein`](subgraphs.md#smoothlimitfull_einstein), §101; [`full_einstein_everywhere`](subgraphs.md#smoothlimitfallingframesfull_einstein_everywhere), §104). That Regge's equations reduce to the rule of §85 near a flat truss is proved only in part (§106). Others have cut a lattice into simplices with diagonals and recovered the graviton of general relativity ([review, section on the lattice weak-field expansion](https://arxiv.org/abs/0901.0964)), and studies of triangulated space conclude that it converges to Einstein's theory ([Brewin and Gentle 2001](https://arxiv.org/abs/gr-qc/0006017)). That is not yet proved in Lean.

## The four assumptions behind weak gravity

{FOUR}

## Masses, the strength of gravity, dark energy (§70)

{constants}

**Still needed.** A new rule. No further proof from the present ones can supply these numbers.

## Is space a truss? (§68, §71, §73)

{truss}

**Still needed.** An observation. A lag with the predicted pattern over the sky would be evidence for a truss; its absence in a test that reaches Planck struts would rule them out.

## Seven supporting results (§68, §72–§76)

"""
doc += "\n\n".join(f"### {t}\n\n{g}" for t, g in tracks.items()) + "\n"

# ---------------------------------------------------------------- subgraphs

sub = """# Subgraphs

Each graph shows everything one theorem rests on. They are generated from the Lean proofs by [`make_graphs.py`](make_graphs.py), so every arrow is a real dependency; arrows already implied by a longer path are left out.

Green boxes are theorems of QTS and grey are its definitions. Purple are the base: facts of analysis from Mathlib, or plain algebra and logic (bookkeeping facts are left out), all resting on Lean's three axioms. Physical assumptions do not appear as boxes, because in Lean they are hypotheses inside each theorem's statement. The [overviews](dependency-graphs.md) show them.
"""
for title, tops in TOPS.items():
    sub += f"\n## {title}\n"
    for t in tops:
        g, n = subgraph(t)
        sub += f"\n### `{t}`\n\n{g}\n"

(ROOT / "docs/dependency-graphs.md").write_text(doc)
(ROOT / "docs/subgraphs.md").write_text(sub)
print("wrote docs/dependency-graphs.md and docs/subgraphs.md")
