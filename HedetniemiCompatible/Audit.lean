/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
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

/-- info: 'HedetniemiCompatible.weaklyCompatible_iff_colorGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms weaklyCompatible_iff_colorGraph

/-- info: 'HedetniemiCompatible.Compatible.exists_closed_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compatible.exists_closed_walk

/-- info: 'HedetniemiCompatible.WeaklyCompatible.exists_closed_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WeaklyCompatible.exists_closed_walk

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
