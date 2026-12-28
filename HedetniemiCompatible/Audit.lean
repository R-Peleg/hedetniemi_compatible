/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Cone
import HedetniemiCompatible.Incompatible
import HedetniemiCompatible.Kneser
import HedetniemiCompatible.LargeGirth
import HedetniemiCompatible.Necessary
import HedetniemiCompatible.Recursive
import HedetniemiCompatible.Sufficient

/-! Axiom audit. The build fails if a main theorem uses anything beyond Lean's three standard
axioms (in particular `sorry`). -/

set_option linter.style.whitespace false
set_option linter.style.longLine false

open HedetniemiCompatible

/-- info: 'HedetniemiCompatible.compatible_of_chromaticNumber_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_chromaticNumber_le_four

/-- info: 'HedetniemiCompatible.compatible_of_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_components

/-- info: 'HedetniemiCompatible.compatible_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_join

/-- info: 'HedetniemiCompatible.compatible_of_isClique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_isClique

/-- info: 'HedetniemiCompatible.colorable_of_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms colorable_of_hom

/-- info: 'HedetniemiCompatible.compatible_iff_forall_chromaticNumber_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_iff_forall_chromaticNumber_eq

/-- info: 'HedetniemiCompatible.compatible_iff_colorGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_iff_colorGraph

/-- info: 'HedetniemiCompatible.weaklyCompatible_iff_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms weaklyCompatible_iff_compatible

/-- info: 'HedetniemiCompatible.Compatible.exists_closed_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compatible.exists_closed_walk


/-- info: 'HedetniemiCompatible.sectional_of_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sectional_of_components

/-- info: 'HedetniemiCompatible.frozen_hubVertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms frozen_hubVertices

/-- info: 'HedetniemiCompatible.Frozen.insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Frozen.insert

/-- info: 'HedetniemiCompatible.compatible_of_rigid_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_rigid_components

/-- info: 'HedetniemiCompatible.compatible_join_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_join_complete

/-- info: 'HedetniemiCompatible.compatible_of_clique_neighbors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_clique_neighbors

/-- info: 'HedetniemiCompatible.Robust.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Robust.join

/-- info: 'HedetniemiCompatible.compatible_join_of_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_join_of_three

/-- info: 'HedetniemiCompatible.compatible_of_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_edges

/-- info: 'HedetniemiCompatible.compatible_of_turzik' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_turzik

/-- info: 'HedetniemiCompatible.Compatible.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compatible.product

/-- info: 'HedetniemiCompatible.compatible_of_frozen_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_frozen_components

/-- info: 'HedetniemiCompatible.compatible_of_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_skeleton

/-- info: 'HedetniemiCompatible.compatible_of_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_degree

/-- info: 'HedetniemiCompatible.Expanding.compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Expanding.compatible

/-- info: 'HedetniemiCompatible.compatible_of_spectralBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_spectralBound

/-- info: 'HedetniemiCompatible.exists_compatible_large_girth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_compatible_large_girth

/-- info: 'HedetniemiCompatible.no_finite_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_finite_basis

/-- info: 'HedetniemiCompatible.Expanding.cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Expanding.cone

/-- info: 'HedetniemiCompatible.SkeletonCondition.cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SkeletonCondition.cone

/-- info: 'HedetniemiCompatible.not_compatible_hajosSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_compatible_hajosSum

/-- info: 'HedetniemiCompatible.exists_critical_pinnedIncompatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_critical_pinnedIncompatible

/-- info: 'HedetniemiCompatible.exists_critical_not_compatible_containing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_critical_not_compatible_containing

/-- info: 'HedetniemiCompatible.exists_critical_not_compatible_clique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_critical_not_compatible_clique

/-- info: 'HedetniemiCompatible.not_compatible_of_hom_kneser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_compatible_of_hom_kneser

/-- info: 'HedetniemiCompatible.not_compatible_kneser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_compatible_kneser

/-- info: 'HedetniemiCompatible.not_compatible_kneser_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_compatible_kneser_three

/-- info: 'HedetniemiCompatible.exists_not_compatible_large_odd_girth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_not_compatible_large_odd_girth

/-- info: 'GraphCity.Pinned.pinnedIncompatible_blowup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Pinned.pinnedIncompatible_blowup

/-- info: 'GraphCity.Kneser.chromaticNumber_kneser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Kneser.chromaticNumber_kneser

/-- info: 'GraphCity.Tucker.octahedral_tucker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Tucker.octahedral_tucker
