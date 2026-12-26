# Nullity and the conditional test

Jin Xu · [Subgroup Permutability in Generalized Dicyclic Groups and Parity Limits](https://doi.org/10.5281/zenodo.25646228) · [ORCID](https://orcid.org/0009-0006-3097-0405)

Additional proof snapshot for preprint v1. These files extend the Lean proofs available in the original archive.

These results cover the finite nullity law, its moments and the corrected conditional test at each level.

Lean 4.37.1 with Std. Run `lake build Solution` and `lake comparator --json`.
Solution contains complete proofs for the statements listed below.
Challenge contains only statements with placeholders and their underlying definitions.
The comparator checks the named types and the actual proofs. A preflight is separate from registration.
Jin Xu planned the research, participated in formalization and checked the results. OpenAI Codex assisted in mathematical reasoning, writing, Lean proofs, testing and statement preparation.

## Targets for comparison

### Groups

[Dicyclic.Inversion.Base.minus](Foundations.lean#L635), [Dicyclic.Inversion.inner_sub](Foundations.lean#L655)

### Flags

[Dicyclic.Flags.move_base](Foundations.lean#L2001), [Dicyclic.Flags.move_dbl](Foundations.lean#L2017), [Dicyclic.Flags.move_soc](Foundations.lean#L2027)

### GroupTypes

[Dicyclic.Types.prune](Foundations.lean#L2146), [Dicyclic.Types.masks_cover](Foundations.lean#L2180)

### Tails

[Dicyclic.Tails.q_pos](FoundationsB.lean#L474), [Dicyclic.Tails.q_nn](FoundationsB.lean#L475), [Dicyclic.Tails.q_mono](FoundationsB.lean#L477), [Dicyclic.Tails.q_one](FoundationsB.lean#L485), [Dicyclic.Tails.P_pos](FoundationsB.lean#L522), [Dicyclic.Tails.sum_left](FoundationsB.lean#L740), [Dicyclic.Tails.sum_right](FoundationsB.lean#L746)

### Variation

[Dicyclic.Variation.outside](FoundationsB.lean#L1954)

### MatrixHit

[Dicyclic.MatrixHit.add_comm](FoundationsB.lean#L2707), [Dicyclic.MatrixHit.add_assoc](FoundationsB.lean#L2712), [Dicyclic.MatrixHit.add_twice](FoundationsB.lean#L2720), [Dicyclic.MatrixHit.eq_iff](FoundationsB.lean#L2723), [Dicyclic.MatrixHit.vectors_translation](FoundationsB.lean#L2754)

### FlagCount

[Dicyclic.Flags.outside](FoundationsB.lean#L3533)

### NullLaw

[Dicyclic.NullLaw.product_size](Solution.lean#L23), [Dicyclic.NullLaw.ratio_cancel](Solution.lean#L38), [Dicyclic.NullLaw.product_error](Solution.lean#L44), [Dicyclic.NullLaw.cross_iff](Solution.lean#L71), [Dicyclic.NullLaw.joint_swap](Solution.lean#L84), [Dicyclic.NullLaw.joint_map_right](Solution.lean#L97), [Dicyclic.NullLaw.joint_map](Solution.lean#L124), [Dicyclic.NullLaw.bad_card](Solution.lean#L136), [Dicyclic.NullLaw.good_pos](Solution.lean#L144), [Dicyclic.NullLaw.ker_power](Solution.lean#L151), [Dicyclic.NullLaw.nullity_spec](Solution.lean#L171), [Dicyclic.NullLaw.common_law](Solution.lean#L179), [Dicyclic.NullLaw.pmf_nn](Solution.lean#L195), [Dicyclic.NullLaw.total_cast](Solution.lean#L202), [Dicyclic.NullLaw.pmf_weighted](Solution.lean#L208), [Dicyclic.NullLaw.pmf_total](Solution.lean#L231), [Dicyclic.NullLaw.regular_scale](Solution.lean#L241), [Dicyclic.NullLaw.regular_sum](Solution.lean#L252), [Dicyclic.NullLaw.average_regular](Solution.lean#L267), [Dicyclic.NullLaw.mat_prob](Solution.lean#L272), [Dicyclic.NullLaw.sub_pos](Solution.lean#L284), [Dicyclic.NullLaw.common_error](Solution.lean#L301)

### NullMoments

[Dicyclic.NullMoments.model](Solution.lean#L743), [Dicyclic.NullMoments.plane_count](Solution.lean#L755), [Dicyclic.NullMoments.factor_inclusion](Solution.lean#L763), [Dicyclic.NullMoments.annihilation](Solution.lean#L780), [Dicyclic.NullMoments.incidences](Solution.lean#L806), [Dicyclic.NullMoments.total](Solution.lean#L830), [Dicyclic.NullMoments.expectation](Solution.lean#L837), [Dicyclic.NullMoments.law_moment](Solution.lean#L851)

### LiftMaps

[Dicyclic.LiftMaps.Target.eq_iff](Solution.lean#L897), [Dicyclic.LiftMaps.mod_linear](Solution.lean#L937), [Dicyclic.LiftMaps.linear_diff](Solution.lean#L946)

### KernelLaw

[Dicyclic.KernelLaw.sum_eq](Solution.lean#L1172), [Dicyclic.KernelLaw.sum_zero](Solution.lean#L1176), [Dicyclic.KernelLaw.sum_swap](Solution.lean#L1179), [Dicyclic.KernelLaw.single](Solution.lean#L1185), [Dicyclic.KernelLaw.rs_eq](Solution.lean#L1196), [Dicyclic.KernelLaw.rs_nat](Solution.lean#L1199), [Dicyclic.KernelLaw.sel_norm](Solution.lean#L1204), [Dicyclic.KernelLaw.sel_const](Solution.lean#L1210), [Dicyclic.KernelLaw.sel_congr](Solution.lean#L1217), [Dicyclic.KernelLaw.sel_mono](Solution.lean#L1225), [Dicyclic.KernelLaw.sel_mul](Solution.lean#L1233), [Dicyclic.KernelLaw.sel_add](Solution.lean#L1241), [Dicyclic.KernelLaw.sel_swap](Solution.lean#L1249), [Dicyclic.KernelLaw.sel_cast](Solution.lean#L1256), [Dicyclic.KernelLaw.sel_one](Solution.lean#L1263), [Dicyclic.KernelLaw.sel_event](Solution.lean#L1266), [Dicyclic.KernelLaw.avg_unit](Solution.lean#L1273), [Dicyclic.KernelLaw.avg_event](Solution.lean#L1289), [Dicyclic.KernelLaw.avg_constant](Solution.lean#L1294), [Dicyclic.KernelLaw.avg_close](Solution.lean#L1298), [Dicyclic.KernelLaw.unsigned_list](Solution.lean#L1313), [Dicyclic.KernelLaw.sel_swap_sum](Solution.lean#L1322), [Dicyclic.KernelLaw.histogram](Solution.lean#L1327), [Dicyclic.KernelLaw.tv_left](Solution.lean#L1351), [Dicyclic.KernelLaw.tv_weighted](Solution.lean#L1377), [Dicyclic.KernelLaw.sel_product](Solution.lean#L1391), [Dicyclic.KernelLaw.last_unit](Solution.lean#L1445), [Dicyclic.KernelLaw.trial_unit](Solution.lean#L1448), [Dicyclic.KernelLaw.matrix_prob](Solution.lean#L1451), [Dicyclic.KernelLaw.last_nat](Solution.lean#L1457), [Dicyclic.KernelLaw.fixed_unit](Solution.lean#L1468), [Dicyclic.KernelLaw.full_meet](Solution.lean#L1473), [Dicyclic.KernelLaw.fixed_error](Solution.lean#L1488)

### FlagLaw

[Dicyclic.FlagLaw.corrected_test](Solution.lean#L1685), [Dicyclic.FlagLaw.level_of_valid](Solution.lean#L1701), [Dicyclic.FlagLaw.upper_card](Solution.lean#L1713), [Dicyclic.FlagLaw.upper_pos](Solution.lean#L1742), [Dicyclic.FlagLaw.corrected_coupled](Solution.lean#L1750), [Dicyclic.FlagLaw.split_flag](Solution.lean#L1775), [Dicyclic.FlagLaw.split_pair](Solution.lean#L1785), [Dicyclic.FlagLaw.cell_split](Solution.lean#L1804), [Dicyclic.FlagLaw.index](Solution.lean#L1828), [Dicyclic.FlagLaw.perLift_restrict](Solution.lean#L1836), [Dicyclic.FlagLaw.perLift_eval](Solution.lean#L1852), [Dicyclic.FlagLaw.lower_size](Solution.lean#L1890), [Dicyclic.FlagLaw.sel_average](Solution.lean#L1898), [Dicyclic.FlagLaw.lower_mass](Solution.lean#L1902), [Dicyclic.FlagLaw.cell_eval](Solution.lean#L1913), [Dicyclic.FlagLaw.corrected_one](Solution.lean#L1941), [Dicyclic.FlagLaw.corrected_linear](Solution.lean#L1962), [Dicyclic.FlagLaw.mass_zero](Solution.lean#L1987), [Dicyclic.FlagLaw.level_test](Solution.lean#L1996)
