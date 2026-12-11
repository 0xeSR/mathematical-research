# Mathematical research by Sai Suhas Rangineeni

Each project includes its manuscript, editable LaTeX, and the verification
material listed in its README.

| Project | Manuscript | Verification scope |
| --- | --- | --- |
| [Fractional Hadwiger](fractional-hadwiger/) | [Integral colouring](fractional-hadwiger/reports/01_Integral_Coloring_Fractional_Hadwiger.pdf) and [fully fractional](fractional-hadwiger/reports/02_Fully_Fractional_Hadwiger.pdf) | Both Lean negations include the verified upstream graph construction. |
| [Colin de Verdière consequences](colin-de-verdiere-consequences/) | [Paper](colin-de-verdiere-consequences/reports/Colin_de_Verdiere_Consequences.pdf) | Lean checks three negations from two explicit upstream theorem hypotheses. |
| [Strong edge-colouring](strong-edge-colouring/) | [Paper](strong-edge-colouring/reports/Strong_Edge_Colouring.pdf) | Lean proves arbitrarily large strong edge-colouring counterexamples. The fractional and asymptotic extensions are analytic. |
| [Primitive polytopes](primitive-polytope/) | [Paper](primitive-polytope/reports/Primitive_Polytope.pdf) | Lean checks the vertex-lifting theorem, fiber counts, deletion certificates, and arithmetic. The paper proves the base classification and cyclic construction. |
| [Borcea's mean-deviation bound](borcea-mean-deviation/) | [Paper](borcea-mean-deviation/reports/Borcea_Mean_Deviation.pdf) | Lean proves the at-most-three-zero theorem for arbitrary degrees and multiplicities. |
| [Reverse entropy power](reverse-entropy/) | [Paper](reverse-entropy/reports/Reverse_Entropy.pdf) | Lean proves the Shannon gap for the explicit law. Measure concavity uses Borell as a theorem hypothesis. |
| [Merino–Welsh inequalities](merino-welsh/) | [Rectangular grids](merino-welsh/reports/Merino_Welsh_Rectangular_Grids.pdf) and [three-spoke reduction](merino-welsh/reports/Merino_Welsh_Three_Spoke_Reduction.pdf) | Lean checks the numerical certificates, all-index scalar grid deductions, and the factor $10/9$ from the three-spoke counting premises. |

I relied heavily on OpenAI language models to write and revise the manuscripts, explore proof strategies, check arguments, and prepare verification materials. Each manuscript includes its own disclosure.
The manuscripts cite the mathematical sources on which the deductions depend.
