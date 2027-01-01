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
  Draft for comment, January 2027
]
#v(0.5em)
#block(inset: (x: 1.2em))[
  *Abstract.* Suppose space is a cubic lattice of spacing $a$, time advances in ticks $h$, and every particle, matter included, obeys the lattice wave rule $sin^2(E h slash 2) = (m h slash 2)^2 + (h slash a)^2 sum_i sin^2(k_i a slash 2)$. We show that (i) at every tick for which the lattice is stable, no single particle can radiate a massless quantum, at any energy and in any direction; (ii) massless Wilson fermions satisfy the spatial rule along an axis if and only if $r^2 = 1$, and violate it off axis; (iii) a composite of $N$ equal massless constituents moving along an axis, however it breaks up, leaves at least $1 slash N$ of its momentum in one quantum. To leading order, ticks and direction enter only through one factor, $chi = sum_i n_i^4 - (h slash a)^2$, between 0 and 1. In a simple model with Planck-length $a$, a proton restructures above $8.3 times 10^18 chi^(-1 slash 4)$ eV, and its photopion losses on the microwave background are then switched off except near the eight body diagonals. A nucleus of $A$ nucleons restructures only at $A$ times that energy. Since the flux above $5 times 10^19$ eV is now measured to be mostly heavy, existing data neither confirm nor exclude a Planck-length spacing. We list what would. The main algebraic statements are checked in the Lean proof assistant.
]

= The rule

Work in units $planck = c = 1$. We assume a cubic lattice in three dimensions and a tick $h$, the same everywhere. Write $lambda = (h slash a)^2$. Every elementary quantum, of mass $m$, obeys
$ sin^2 (E h)/2 = ((m h)/2)^2 + lambda sum_i sin^2 (k_i a)/2 . $ <rule>
This is the ordinary second-difference wave equation in space and time. All waves are stable only if the right-hand side never exceeds 1, so $lambda <= 1 slash 3$ for light. Smooth time is the limit $h -> 0$, where @rule becomes $E^2 = m^2 + sum_i (2 slash a)^2 sin^2(k_i a slash 2)$. An earlier draft of this paper treated only that limit, and only motion along an axis.

For motion along the unit vector $bold(n)$ with $k a << 1$ and $E >> m$,
$ E approx k - chi (k^3 a^2) / 24 + m^2 / (2 k) , quad chi = sum_i n_i^4 - lambda . $ <approx>
That is, $E^2 = k^2 + m^2 + eta thin k^4 slash E_"P"^2$ with $eta = -chi slash 12$ when $a$ is the Planck length $1 slash E_"P"$, $E_"P" = 1.22 times 10^28$ eV. Since $sum_i n_i^4 >= 1 slash 3$, stability gives $chi >= 0$: light never outruns $c$. @chi lists the values used below.

#figure(
  table(
    columns: (auto, auto, auto), stroke: none, align: (left, center, center), inset: (x: 8pt, y: 3pt),
    table.hline(stroke: 0.6pt),
    [], [*Smooth time* ($lambda = 0$)], [*Largest tick* ($lambda = 1 slash 3$)],
    table.hline(stroke: 0.4pt),
    [Along an axis], [$1$], [$2 slash 3$],
    [Average over the sky], [$3 slash 5$], [$4 slash 15$],
    [Along a body diagonal], [$1 slash 3$], [$0$],
    table.hline(stroke: 0.6pt),
  ),
  caption: [The lag factor $chi$. Ticks reduce the lag in every direction but remove it only along the body diagonals, and only at the largest tick.],
) <chi>

The rule selects a preferred frame, which we take to be close to that of the microwave background. Lorentz violation of this quadratic type has been studied for a long time @cg @maccione @auger. What is specific here is that a single rule with no free coefficient is imposed on all quanta, including the constituents of hadrons.

= A single quantum cannot radiate

*Result 1.* Let the lattice be stable for a particle of mass $m$. Then for all $bold(p)$ and $bold(k)$, $E_m (bold(p) + bold(k)) <= E_m (bold(p)) + E_0 (bold(k))$.

_Proof._ Put $C^2 = 1 - 3 lambda$, which is not negative, and choose $beta$ with $C^2 cos beta = C^2 - (m h)^2 slash 2$, which stability allows. To a wave attach the unit vector
$ u_beta (bold(k)) = (C e^(i beta), thin sqrt(lambda) e^(i k_1 a), thin sqrt(lambda) e^(i k_2 a), thin sqrt(lambda) e^(i k_3 a)) $
in $CC^4$, read as an eight-dimensional real space. By @rule, $cos(E_m (bold(k)) h)$ is the inner product of $u_0 (bold(0))$ and $u_beta (bold(k))$, so the phase $E h$ is the angle between them. Likewise $E_0 (bold(k)) h$ is the angle between $u_beta (bold(p))$ and $u_beta (bold(p) + bold(k))$. Angles obey the triangle inequality. #h(1fr) $square$

Vacuum Cherenkov emission of light or gravitational waves by a point particle is therefore forbidden, although each wave travels slower than $c$. The bounds of @mn on slow gravitational waves assume matter that does _not_ share the slowing, and do not apply directly. With ticks, energy is conserved only up to multiples of $2 pi slash h$; at cosmic-ray energies, $10^(-8)$ of that scale, this makes no difference.

If matter did not share the rule, the test would be severe. A leading-order estimate for a charged point particle that keeps $E = p$, while light follows @rule with Planck-length $a$, gives a stopping length of $240 thin ell_"P" slash (alpha chi xi^3)$ with $xi = E slash E_"P"$: about $chi^(-1)$ micrometres at $10^20$ eV. The rule must be shared to high accuracy.

= What this asks of lattice fermions

Massless Wilson fermions with coefficient $r$ in smooth time have, along one axis with $x = k a$,
$ a^2 E^2 = sin^2 x + r^2 (1 - cos x)^2 = 4 sin^2 x/2 + (r^2 - 1)(1 - cos x)^2 . $
*Result 2.* They obey the smooth-time form of @rule along an axis if and only if $r^2 = 1$. For $r^2 = 1$ and two nonzero components $x$, $y$, $a^2 E^2$ exceeds the value in @rule by $2(1 - cos x)(1 - cos y)$.

Wilson fermions on a cubic lattice therefore outrun light off axis at order $(k a)^2$. Dirac matter built on half steps, with $p_i = (2 slash a) sin(k_i a slash 2)$, squares exactly to @rule in every direction. Its extra species are not treated here. With ticks the same statements hold for $(2 slash h) sin(E h slash 2)$ in place of $E$, provided the time step of the fermion equation is also a half step. The lattice Dirac–Kähler equation @bj is a natural setting, since its square is also the lattice Klein–Gordon operator.

= Composite particles

Result 1 has a converse side: several quanta sharing a momentum hold _more_ energy than one quantum carrying it all. For three equal shares the excess is $(8 slash 9) chi k^3 a^2 slash 24$ to leading order. At $10^20$ eV with Planck-length $a$ this corresponds to an available mass $sqrt(2 E Delta E) approx 220 sqrt(chi)$ GeV, so a proton can break up energetically. It cannot, however, be stopped.

*Result 3.* Let $0 < lambda < 1$ and let $N$ massless quanta share a momentum $k$ equally along an axis, with $k a slash N <= pi$. If they evolve into any number of quanta moving along that axis with the same total momentum and no more energy, at least one carries momentum $>= k slash N$.

_Proof._ Along an axis $E h slash 2 = F(k a slash 2)$ with $F(y) = arcsin(sqrt(lambda) sin y)$, and $F''$ is negative on $(0, pi slash 2)$, so $F$ is strictly concave there with $F(0) = 0$. Put $X = k a slash 2$, let the final shares be $y_i >= 0$ with $sum y_i = X$, and suppose all $y_i < X slash N$. Concavity gives $F(y_i) > y_i F(X slash N) slash (X slash N)$ whenever $y_i > 0$. Summing gives $sum F(y_i) > N F(X slash N)$, which exceeds the energy available. #h(1fr) $square$

For a proton treated as three quarks, one third of the momentum survives any cascade. Binding and mass energies are neglected. At $10^20$ eV they are smaller than the terms kept by a factor of order $10^(-5) slash chi$.

*Restructuring.* In leading order a constituent of mass $m$ with momentum share $z$ adds $(m^2 slash z - Lambda^2 z^3) slash 2E$ to the energy, where $Lambda^2 = chi E^4 slash 12 E_"P"^2$. Moving a share $t$ between two constituents that each hold $s$ changes the bracket by
$ t^2 [ (2 m^2) / (s (s^2 - t^2)) - 6 s Lambda^2 ] , $
which is non-negative for all $0 < t < s$ if and only if $3 s^4 Lambda^2 <= m^2$. Taking $N$ equal constituents, $s = 1 slash N$ and $m = M slash N$, equal sharing is stable up to
$ E_* = chi^(-1 slash 4) sqrt(2 N M E_"P") . $ <estar>
For a proton ($N = 3$) this is $8.3 times 10^18 chi^(-1 slash 4)$ eV: $9.2 times 10^18$ eV along an axis and $1.2 times 10^19$ eV for the sky-averaged $chi$, both at the largest tick. For other spacings it scales as $a^(-1 slash 2)$. Above $E_*$ one constituent takes over the momentum. This is a crude model of a hadron: gluons, sea quarks and the true momentum distribution are ignored, so @estar should be read as an order of magnitude.

*Nuclei.* A nucleus of $A$ nucleons has $N$ and $M$ both $A$ times larger, so its threshold is $A E_*$: for $chi = 1$, $3 times 10^19$ eV for helium, $1.2 times 10^20$ eV for nitrogen and $5 times 10^20$ eV for iron. Below it the nucleons share the momentum equally and the lattice terms of the free and bound nucleon cancel, so a heavy nucleus keeps its ordinary structure and losses.

= Photopion production

Below we treat the restructured proton as one quantum. In $p + gamma -> p + pi$ on a head-on photon of energy $omega$, the energy balance supplies at most $2 omega$. If one product, of mass $m >= m_pi$, takes the smaller share $z <= 1/2$, the cost is at least
$ m^2 / (2 z E) + chi (E xi^2 z (1 - z)) / 8 >= m xi sqrt(chi/8) . $ <cost>
At $E = 5 times 10^19$ eV the right-hand side is $0.2 sqrt(chi)$ eV, whereas a microwave photon of $3$ meV, several times the mean, supplies $6$ meV. Every momentum share is unaffordable for $chi >= 10^(-3)$ (@fig). With both masses included, the process opens for such a photon only at $chi lt.tilde 4 times 10^(-4)$, which at the largest tick means within about $1 degree$ of a body diagonal, or 0.06% of the sky. If $lambda$ falls short of $1 slash 3$ by more than that amount, it stays shut everywhere.

#figure(
  placement: auto,
  image("figure1.svg", width: 82%),
  caption: [Energy cost of making a neutral pion at $5 times 10^19$ eV against the pion's momentum share, including both masses, for a restructured proton on a Planck-length lattice. The minimum is 0.28 eV for $chi = 1$, 0.14 eV for $chi = 4 slash 15$ and 0.028 eV for $chi = 0.01$, against 2.7 meV without the lattice term.],
) <fig>

*A prediction.* Ticks therefore leave the effect in place and add a pattern. Protons on a Planck-length lattice show no GZK losses, except possibly from eight narrow spots on the sky at the corners of a cube. The pattern requires one lattice orientation across the whole path.

= Neutral pions

The same rule restricts $pi^0 -> gamma gamma$. Photons taking shares $z$ and $1 - z$ are affordable if and only if
$ chi E^4 z (1 - z) <= 4 m_pi^2 E_"P"^2 . $ <pizero>
Above $E_pi = 2 chi^(-1 slash 4) sqrt(m_pi E_"P") = 2.6 times 10^18 chi^(-1 slash 4)$ eV an equal split is forbidden, and the allowed shares shrink towards the ends. If the decay is otherwise uniform in $z$, the rate falls by the factor $1 - sqrt(1 - (E_pi slash E)^4)$. Air showers of protons above about $10^19$ eV can contain such pions in their first interactions. They would then carry more energy into the hadronic part of the shower. We have not simulated this.

= Comparison with data

*Composition.* From the depth of shower maximum, the Pierre Auger Collaboration finds that cosmic rays become heavier and purer with energy, that a large fraction of light nuclei between 50 and 100 EeV is excluded, and that protons interacting with the microwave background do not cause the observed suppression @augermass. IceCube's search for the neutrinos that photopion losses would make limits protons to about 70% of the flux above 30 EeV, if sources evolve at least as strongly as star formation @icecube. In the present model heavy nuclei at these energies lie below their threshold $A E_*$, so this flux is compatible with a Planck-length lattice but does not test it.

*Proton-only analysis.* That Lorentz violation can remove the GZK cutoff is known @cg. Maccione _et al._ @maccione, assuming protons and fitting the suppression as a GZK feature, find $eta gt.tilde -10^(-3)$ when the proton and pion coefficients are negative and nearly equal, as they are here. @approx has $eta = -0.083 chi$. Read that way, a Planck-length spacing would be excluded and $a lt.tilde 0.1 chi^(-1 slash 2) ell_"P"$ would be needed. The composition measurements remove the premise of that analysis, and we no longer regard the exclusion as established.

*Mixed-composition propagation.* Auger quotes $delta_("had",2) < 10^(-57)$ eV#super[−2] at $5 sigma$ @auger. That is a limit on positive coefficients; the paper does not fit negative ones, for which it expects smaller effects. It also takes the pion coefficient to be twice the proton's. The present rule gives $delta = -chi a^2 slash 12 = -5.6 times 10^(-58) chi$ eV#super[−2] with equal coefficients, so the limit does not apply.

*Showers.* Auger has used fluctuations in the number of muons to bound negative pion coefficients, independently of composition @augermuon. That analysis is for violation of first order in $E slash E_"P"$, and leaves the second order, which is the one needed here, to future work. @pizero gives the energy from which to look.

*Light and gravity at lower energies.* These tests are passed by wide margins and so say little. Arrival times of TeV photons from GRB 221009A require a quadratic scale above $6 times 10^(-8) E_"P"$ @lhaaso, where @approx gives $sqrt(12 slash chi) E_"P"$. Rotating resonators find no anisotropy in the speed of light at $10^(-18)$ @nagel, where the lattice predicts about $10^(-57)$ for light of 1 eV. Gravitational waves and gamma rays from GW170817 kept pace to between $-3 times 10^(-15)$ and $7 times 10^(-16)$ @gw, as expected if both obey @rule.

*What would decide it.* #h(0.2em) (a) Photopion losses, or the neutrinos or photons they produce, tied to protons above $5 times 10^19$ eV arriving from ordinary directions would exclude Planck-length $a$ in this model. (b) Protons at those energies with no such losses would favour a rule of this kind over standard propagation, though not a lattice in particular. (c) A second-order analysis of muon fluctuations would test @pizero without needing protons from cosmological distances.

= Limitations

- *Radiative stability.* With interactions, Planck-scale Lorentz violation generically feeds into low-energy terms unsuppressed by $E slash E_"P"$ unless parameters are finely tuned @collins. We offer no mechanism that prevents this. It is the most serious theoretical objection.
- *Direction.* Result 1 holds exactly for every direction and every stable tick. Result 3 is for motion along one axis. The energies @estar, @cost and @pizero use the leading expansion @approx and products collinear with the parent.
- *Rates.* Results 1–3 are kinematic. The micrometre stopping length is a tree-level estimate for a point particle, and the time a proton takes to restructure is not computed.
- *Existing bounds.* We rely on published analyses, none of which fits this rule with its sign, equal coefficients and direction dependence. A dedicated fit is needed.
- *Novelty.* We have not found @estar, Result 3 or the geometric proof of Result 1 in a brief literature search. We would be grateful for references.

= Formal verification

The statements below are proved in Lean 4 with Mathlib, using no axioms beyond Lean's standard three. The proofs establish the mathematics from the stated assumptions, not the assumptions themselves. For light, the expansion @approx is proved with an error bound: $E^2$ equals $k^2 (1 - chi (k a)^2 slash 12)$ to within $k^2 (k a)^4 slash 30$ for every stable tick and direction. The mass term in @approx was checked numerically only. Source: #link("https://github.com/wwwourstudio/QuantumTrussSpacetime")[github.com/wwwourstudio/QuantumTrussSpacetime], sections 59, 60, 66 and 68.

#set par(justify: false)
#table(
  columns: (1fr, 1.5fr), stroke: none, inset: (y: 3pt), align: left,
  table.hline(stroke: 0.6pt),
  [*Statement*], [*Lean theorem*],
  table.hline(stroke: 0.4pt),
  [@rule from the phase; light at most $c$], [`tickPhase_rule`, `light_at_most_c`],
  [$chi >= 0$; small $chi$ is near a diagonal], [`lagFactor_nonneg`, `near_diagonal`],
  [@approx for light, with its error], [`energy_lag`, `cubic_lag`],
  [Result 1], [`no_radiation_ticks`; smooth time: `no_radiation`],
  [Result 2], [`wilson_matches_iff`, `wilson_mismatch`],
  [Half-step Dirac matter], [`half_step_dirac`],
  [Result 3], [`leading_fragment_ticks`; smooth time: `leading_fragment`],
  [Stability and @estar], [`equal_split_stable`, `remodelling_ticks`],
  [Nuclei], [`remodelling_nucleus`],
  [@cost and its use], [`pion_cost`, `pion_shut_ticks`],
  [@pizero], [`pion_decay_shares`, `pion_no_equal_split`],
  table.hline(stroke: 0.6pt),
)

#set par(justify: true)
*Acknowledgement.* The derivations, proofs and text were prepared with the help of an AI assistant (Claude).

#set text(size: 9.5pt)
#bibliography("refs.yml", title: "References", style: "american-physics-society")
