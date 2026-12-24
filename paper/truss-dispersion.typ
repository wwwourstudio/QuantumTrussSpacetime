#set document(title: "Cosmic-ray tests of a universal lattice dispersion relation")
#set page(paper: "a4", margin: (x: 2.4cm, y: 2.3cm), numbering: "1")
#set text(font: "New Computer Modern", size: 10.5pt)
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")
#show heading: it => block(above: 1.3em, below: 0.7em, it)
#set math.equation(numbering: "(1)", supplement: [Eq.])
#show raw: set text(size: 9pt)
#show link: set text(fill: rgb("#24476b"))

#align(center)[
  #text(16pt, weight: "bold")[Cosmic-ray tests of a universal\ lattice dispersion relation]
  #v(0.4em)
  [Author name and affiliation]
  #v(0.2em)
  Draft for comment, December 2026
]
#v(0.5em)
#block(inset: (x: 1.2em))[
  *Abstract.* Suppose space is a lattice of spacing $a$ and every particle, matter included, obeys the lattice wave rule $E^2 = m^2 + sum_i (2 slash a)^2 sin^2(k_i a slash 2)$. We show that (i) no single particle can then radiate a massless quantum, at any energy and in any dimension; (ii) massless Wilson fermions satisfy the rule along a lattice axis if and only if $r^2 = 1$, and violate it off axis; (iii) a composite particle of $N$ equal constituents moving along an axis, however it breaks up, leaves at least $1 slash N$ of its momentum in one quantum, if binding energy is neglected. In a simple model, equal sharing among constituents becomes unstable above $E = sqrt(2 N M E_"P")$, or $8.3 times 10^18$ eV for a proton if $a$ is the Planck length. For such a restructured proton, photopion production on the microwave background is switched off. If the observed suppression of cosmic rays near $5 times 10^19$ eV is the GZK effect on protons, a Planck-length spacing is excluded. The algebraic statements are checked in the Lean proof assistant.
]

= The rule

Work in units $planck = c = 1$. A chain of identical masses joined by springs has frequencies $omega(k) = (2 slash a) |sin(k a slash 2)|$. We assume a cubic lattice on which every elementary quantum, of mass $m$, obeys
$ E^2 = m^2 + S(bold(k))^2, quad S(bold(k)) = [sum_i (2/a sin (k_i a)/2)^2]^(1/2) . $ <rule>
For motion along an axis with $k a << 1$ and $E >> m$,
$ E approx k - (k^3 a^2) / 24 + m^2 / (2 k) , $ <approx>
that is, $E^2 = k^2 + m^2 + eta thin k^4 slash E_"P"^2$ with $eta = -1/12$ when $a$ is the Planck length $1 slash E_"P"$, $E_"P" = 1.22 times 10^28$ eV. The rule selects a preferred frame, which we take to be close to that of the microwave background.

Lorentz violation of this quadratic type has been studied for a long time @cg @maccione @auger. What is specific here is that a single rule with no free coefficient is imposed on all quanta, including the constituents of hadrons.

= A single quantum cannot radiate

*Result 1.* For all $bold(p)$, $bold(k)$ and $m$, $E_m (bold(p) + bold(k)) <= E_m (bold(p)) + E_0 (bold(k))$.

_Proof._ From $|sin(x+y)| <= |sin x| + |sin y|$ and the triangle inequality, $S(bold(p)+bold(k)) <= S(bold(p)) + S(bold(k))$. Then $sqrt(m^2 + (A+B)^2) <= sqrt(m^2 + A^2) + B$ for $A, B >= 0$. #h(1fr) $square$

Along one axis the inequality is strict for massless quanta below the zone edge. Vacuum Cherenkov emission of light or gravitational waves by a point particle is therefore forbidden, although each wave travels slower than $c$. The bounds of @mn on slow gravitational waves assume matter that does _not_ share the slowing, and do not apply directly.

If matter did not share it, the test would be severe. A leading-order estimate for a charged point particle that keeps $E = p$, while light follows @rule with Planck-length $a$, gives a stopping length of $240 thin ell_"P" slash (alpha xi^3)$ with $xi = E slash E_"P"$: about one micrometre at $10^20$ eV. The rule must be shared to high accuracy.

= What this asks of lattice fermions

Massless Wilson fermions with coefficient $r$ have, along one axis with $x = k a$,
$ a^2 E^2 = sin^2 x + r^2 (1 - cos x)^2 = 4 sin^2 x/2 + (r^2 - 1)(1 - cos x)^2 . $
*Result 2.* They obey @rule along an axis if and only if $r^2 = 1$. For $r^2 = 1$ and two nonzero components $x$, $y$, $a^2 E^2$ exceeds the value in @rule by $2(1 - cos x)(1 - cos y)$.

Wilson fermions on a cubic lattice therefore outrun light off axis at order $(k a)^2$. Dirac matter built on half steps, with $p_i = (2 slash a) sin(k_i a slash 2)$, squares exactly to @rule in every direction. Its extra species are not treated here. The lattice Dirac–Kähler equation @bj is a natural setting, since its square is also the lattice Klein–Gordon operator.

= Composite particles

Result 1 has a converse side: several quanta sharing a momentum hold _more_ energy than one quantum carrying it all. For three equal shares the excess is exactly $(2 slash a) dot 4 sin^3(k a slash 6)$. At $10^20$ eV with Planck-length $a$ this corresponds to an available mass $sqrt(2 E Delta E) approx 220$ GeV, so a proton can break up energetically. It cannot, however, be stopped.

*Result 3.* Let $N$ massless quanta share a momentum $k$ equally along an axis, with $k a slash (2N) <= pi$. If they evolve into any number of quanta moving along that axis with the same total momentum and no more energy, at least one carries momentum $>= k slash N$.

_Proof._ Put $X = k a slash 2$, let the final shares be $y_i >= 0$ with $sum y_i = X$, and suppose all $y_i < X slash N$. Since $sin y slash y$ is strictly decreasing on $(0, pi]$, $sin y_i > y_i sin(X slash N) slash (X slash N)$ whenever $y_i > 0$. Summing gives $sum sin y_i > N sin(X slash N)$, which exceeds the energy available. #h(1fr) $square$

For a proton treated as three quarks, one third of the momentum survives any cascade. Binding and mass energies are neglected. At $10^20$ eV they are smaller than the terms kept by a factor of about $10^(-5)$.

*Restructuring.* In leading order a constituent of mass $m$ with momentum share $z$ adds $(m^2 slash z - Lambda^2 z^3) slash 2E$ to the energy, where $Lambda^2 = E^4 slash 12 E_"P"^2$. Moving a share $t$ between two constituents that each hold $h$ changes the bracket by
$ t^2 [ (2 m^2) / (h (h^2 - t^2)) - 6 h Lambda^2 ] , $
which is non-negative for all $0 < t < h$ if and only if $3 h^4 Lambda^2 <= m^2$. Taking $N$ equal constituents, $h = 1 slash N$ and $m = M slash N$, equal sharing is stable up to
$ E_* = sqrt(2 N M E_"P") . $ <estar>
For a proton ($N = 3$) this is $8.3 times 10^18$ eV. For other spacings it scales as $a^(-1 slash 2)$. Above $E_*$ one constituent takes over the momentum. This is a crude model of a hadron: gluons, sea quarks and the true momentum distribution are ignored, so @estar should be read as an order of magnitude.

= Photopion production

Below we treat the restructured proton as one quantum. In $p + gamma -> p + pi$ on a head-on photon of energy $omega$, the energy balance supplies at most $2 omega$. If one product, of mass $m >= m_pi$, takes the smaller share $z <= 1/2$, the cost is at least
$ m^2 / (2 z E) + (E xi^2 z (1 - z)) / 8 >= (m xi) / sqrt(8) . $ <cost>
At $E = 5 times 10^19$ eV the right-hand side is $0.2$ eV, whereas a microwave photon of $3$ meV, several times the mean, supplies $6$ meV. Every momentum share is unaffordable (@fig). Protons on a Planck-length lattice would show no GZK losses.

#figure(
  image("figure1.svg", width: 82%),
  caption: [Energy cost of making a neutral pion at $5 times 10^19$ eV against the pion's momentum share, including both masses. The lattice term lifts the minimum from about 3 meV to about 0.3 eV, far above what a microwave photon supplies.],
) <fig>

= Comparison with data

*Proton spectrum.* That Lorentz violation can remove the GZK cutoff is known @cg. Maccione _et al._ @maccione, assuming protons and fitting the suppression as a GZK feature, bound the dimension-six proton coefficient at about $10^(-6)$ in Planck units, or about $10^(-3)$ when the proton and pion coefficients are negative and nearly equal. @approx has $|eta| = 0.083$. On that reading a Planck-length spacing is excluded and $a lt.tilde 0.1 thin ell_"P"$ is needed.

*Mixed composition.* The Pierre Auger Collaboration, allowing for heavier nuclei, quotes $delta_("had",2) < 10^(-57)$ eV#super[−2] @auger. The present rule gives a magnitude of $a^2 slash 12 = 5.6 times 10^(-58)$ eV#super[−2] for Planck-length $a$, about half of that limit, with negative sign. How that limit transfers to this sign and to composite nuclei needs a dedicated analysis.

*What would decide it.* The proton fraction above $5 times 10^19$ eV, and whether those protons show photopion losses. A proton-dominated flux with a GZK suppression excludes Planck-length $a$ under this rule.

= Limitations

- *Radiative stability.* With interactions, Planck-scale Lorentz violation generically feeds into low-energy terms unsuppressed by $E slash E_"P"$ unless parameters are finely tuned @collins. We offer no mechanism that prevents this. It is the most serious theoretical objection.
- *Direction.* Result 1 holds for every direction of a cubic lattice. The composite results are for motion along one axis.
- *Rates.* Results 1–3 are kinematic. The micrometre stopping length is a tree-level estimate for a point particle, and the time a proton takes to restructure is not computed.
- *Other bounds.* Limits from ultra-high-energy photons and from air-shower development, where neutral-pion decay would also be modified, are not evaluated.
- *Novelty.* We have not found @estar or Result 3 in a brief literature search. We would be grateful for references.

= Formal verification

The statements below are proved in Lean 4 with Mathlib, using no axioms beyond Lean's standard three. The proofs establish the mathematics from the stated assumptions, not the assumptions themselves. Source: #link("https://github.com/wwwourstudio/QuantumTrussSpacetime")[github.com/wwwourstudio/QuantumTrussSpacetime], sections 59 and 60.

#table(
  columns: (1fr, 1.5fr), stroke: none, inset: (y: 3pt),
  table.hline(stroke: 0.6pt),
  [*Statement*], [*Lean theorem*],
  table.hline(stroke: 0.4pt),
  [Result 1], [`no_radiation`, `no_radiation_strict`],
  [Result 2], [`wilson_matches_iff`, `wilson_mismatch`],
  [Half-step Dirac matter], [`half_step_dirac`],
  [Three-body excess], [`bundle_excess`],
  [Result 3], [`leading_fragment`],
  [Stability and @estar], [`equal_split_stable`, `remodelling_energy`],
  [@cost and its use], [`pion_cost`, `pion_production_shut`],
  table.hline(stroke: 0.6pt),
)

*Acknowledgement.* The derivations, proofs and text were prepared with the help of an AI assistant (Claude).

#set text(size: 9.5pt)
#bibliography("refs.yml", title: "References", style: "american-physics-society")
