module

public import TriangleRegularization.Frame
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace TriangleRegularization

def Consistent (s : List Nat) (t h : Hyp) : Prop := ∀ x ∈ s, h x = t x

def Seen (s : List Nat) (t : Hyp) (a : Label) : Prop :=
  ∃ z ∈ s, t z = some a

def Extra (h : Hyp) (x : Nat) : Prop :=
  ∃ a : Label, Emits h a ∧ x ∈ a ∧ h x ≠ some a

/-- On the triangle class this counts emitted set names containing the query:
zero outside, one for the predicted name, or two if there is another such name. -/
noncomputable def score (h : Hyp) (x : Nat) : Nat := by
  classical
  exact if h x = none then 0 else if Extra h x then 2 else 1

def Minimizes (s : List Nat) (t g : Hyp) (x : Nat) : Prop :=
  IsTriangle g ∧ Consistent s t g ∧
  ∀ h, IsTriangle h → Consistent s t h → score g x ≤ score h x

theorem score_eq_zero (h : Hyp) (x : Nat) : score h x = 0 ↔ h x = none := by
  classical
  by_cases hz : h x = none
  · simp [score, hz]
  · by_cases he : Extra h x <;> simp [score, hz, he]

theorem score_at_most_one_forces_label (h : Hyp) (x : Nat) (a : Label)
    (hn : h x ≠ none) (he : Emits h a) (hma : x ∈ a) (hle : score h x ≤ 1) :
    h x = some a := by
  classical
  by_contra hbad
  have hmore : Extra h x := ⟨a, he, hma, hbad⟩
  simp [score, hn, hmore] at hle

theorem score_one_of_unique (h : Hyp) (x : Nat) {a : Label}
    (hx : h x = some a) (hu : ∀ b, Emits h b → x ∈ b → b = a) : score h x = 1 := by
  classical
  have hn : ¬ Extra h x := by
    rintro ⟨b, hb, hmem, hne⟩
    exact hne ((hu b hb hmem).symm ▸ hx)
  simp [score, hx, hn]

theorem minimizer_exists {s : List Nat} {t : Hyp} (ht : IsTriangle t) (x : Nat) :
    ∃ g, Minimizes s t g x := by
  classical
  let P (n : Nat) := ∃ h, IsTriangle h ∧ Consistent s t h ∧ score h x = n
  by_cases h0 : P 0
  · obtain ⟨h, hh, hc, hv⟩ := h0
    refine ⟨h, hh, hc, ?_⟩
    intro g _ _
    rw [hv]
    exact Nat.zero_le _
  · by_cases h1 : P 1
    · obtain ⟨h, hh, hc, hv⟩ := h1
      refine ⟨h, hh, hc, ?_⟩
      intro g hg hgc
      rw [hv]
      exact Nat.one_le_iff_ne_zero.mpr (fun hz => h0 ⟨g, hg, hgc, hz⟩)
    · have ht₂ (h : Hyp) (hh : IsTriangle h) (hc : Consistent s t h) :
          score h x = 2 := by
        by_cases hz : h x = none
        · exact False.elim (h0 ⟨h, hh, hc, (score_eq_zero h x).mpr hz⟩)
        · by_cases he : Extra h x
          · simp [score, hz, he]
          · exact False.elim (h1 ⟨h, hh, hc, by simp [score, hz, he]⟩)
      have hc : Consistent s t t := fun _ _ => rfl
      refine ⟨t, ht, hc, ?_⟩
      intro g hg hgc
      rw [ht₂ t ht hc, ht₂ g hg hgc]

def shift (b : Nat) : Nat ↪ Nat :=
  ⟨fun i => b + i, fun _ _ h => Nat.add_left_cancel h⟩

def fresh (excl : Label) (m : Nat) : Label :=
  (Finset.range m).map (shift (excl.sup id + 1))

theorem fresh_card (excl : Label) (m : Nat) : (fresh excl m).card = m := by
  simp [fresh]

theorem fresh_excluded {excl : Label} {m x : Nat} (h : x ∈ fresh excl m) : x ∉ excl := by
  intro hf
  change x ∈ (Finset.range m).map (shift (excl.sup id + 1)) at h
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
  change excl.sup id + 1 + j = x at hj
  have hbound : x ≤ excl.sup id := Finset.le_sup (f := id) hf
  have hlt : excl.sup id < x := by
    rw [← hj]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
  exact Nat.not_lt_of_ge hbound hlt

private def highChoice (i : Fin 3) : Fin 3 := if i = 2 then 1 else 2

private theorem highChoice_ne : ∀ i : Fin 3, highChoice i ≠ i := by
  intro i
  rcases fin3_values i with rfl | rfl | rfl <;> decide

private def topOrient : Orient := fun i => ⟨highChoice i, highChoice_ne i⟩

def topper (u v w : Label) : Hyp :=
  fun x => if x ∈ u ∪ v then some (u ∪ v) else if x ∈ w then some (u ∪ w) else none

theorem topper_class {u v w : Label} (huv : Disjoint u v) (huw : Disjoint u w)
    (hvw : Disjoint v w) (hu : u.card = v.card) (hv : v.card = w.card) :
    IsTriangle (topper u v w) := by
  let f := Frame.fromCells u v w huv huw hvw hu hv
  have hn₂ : f.name 2 = u ∪ v := by
    simpa [f] using (f.name_eq_union (i := 2) (j := 0) (k := 1)
      (by decide) (by decide) (by decide))
  have hn₁ : f.name 1 = u ∪ w := by
    simpa [f] using (f.name_eq_union (i := 1) (j := 0) (k := 2)
      (by decide) (by decide) (by decide))
  refine ⟨f, topOrient, ?_⟩
  funext x
  by_cases xu : x ∈ u
  · have hz : f.zone x = some 0 := (f.zone_some x 0).mpr (by simpa [f] using xu)
    simp [topper, Frame.eval, hz, topOrient, highChoice, hn₂, xu]
  · by_cases xv : x ∈ v
    · have hz : f.zone x = some 1 := (f.zone_some x 1).mpr (by simpa [f] using xv)
      simp [topper, Frame.eval, hz, topOrient, highChoice, hn₂, xv]
    · by_cases xw : x ∈ w
      · have hz : f.zone x = some 2 := (f.zone_some x 2).mpr (by simpa [f] using xw)
        simp [topper, Frame.eval, hz, topOrient, highChoice, hn₁, xu, xv, xw]
      · have hz : f.zone x = none := (f.zone_none x).mpr (by
          intro i
          rcases fin3_values i with rfl | rfl | rfl
          · simpa only [f, Frame.fromCells_zero] using xu
          · simpa only [f, Frame.fromCells_one] using xv
          · simpa only [f, Frame.fromCells_two] using xw)
        simp [topper, Frame.eval, hz, xu, xv, xw]

private theorem emits_topper {u v w a : Label} (h : Emits (topper u v w) a) :
    a = u ∪ v ∨ a = u ∪ w := by
  obtain ⟨z, hz⟩ := h
  by_cases huv : z ∈ u ∪ v
  · left
    have hm : u ∪ v = a := by simpa [topper, huv] using hz
    exact hm.symm
  · by_cases hw : z ∈ w
    · right
      have hm : u ∪ w = a := by simpa [topper, huv, hw] using hz
      exact hm.symm
    · simp [topper, huv, hw] at hz

private theorem split_avoids_query :
    ∀ (i : Fin 3) (r : Option (Fin 3)), ∃ j k : Fin 3,
      j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ r ≠ some j := by
  intro i r
  have pair : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
    rcases fin3_values i with rfl | rfl | rfl
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  obtain ⟨j, k, hji, hki, hjk⟩ := pair
  by_cases hr : r = some j
  · exact ⟨k, j, hki, hji, Ne.symm hjk, fun h => hjk (Option.some.inj (hr.symm.trans h))⟩
  · exact ⟨j, k, hji, hki, hjk, hr⟩

theorem one_seen_witness (f : Frame) (o : Orient) (s : List Nat) {a : Label}
    (ha : Seen s (f.eval o) a)
    (hu : ∀ b, Seen s (f.eval o) b → b = a) (x : Nat) :
    ∃ h, IsTriangle h ∧ Consistent s (f.eval o) h ∧
      (x ∈ a → score h x = 1) ∧ (x ∉ a → h x = none) := by
  classical
  obtain ⟨z, _, hza⟩ := ha
  obtain ⟨i, hia, _⟩ := f.eval_some o hza
  obtain ⟨j,k,hji,hki,hjk,hno⟩ := split_avoids_query i (f.zone x)
  let u := f.cell j
  let v := f.cell k
  have he : a = u ∪ v := hia.trans (f.name_eq_union hji hki hjk)
  let E : Label := insert x (s.toFinset ∪ a)
  let w := fresh E u.card
  have hW (t : Nat) (ht : t ∈ w) : t ∉ E := fresh_excluded ht
  have hUW : Disjoint u w := Finset.disjoint_left.mpr (by
    intro t htu htw
    exact hW t htw (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (he.symm ▸ (Finset.mem_union_left v htu)))))
  have hVW : Disjoint v w := Finset.disjoint_left.mpr (by
    intro t htv htw
    exact hW t htw (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (he.symm ▸ (Finset.mem_union_right u htv)))))
  have hcard : v.card = w.card := (f.equal k j).trans (fresh_card E u.card).symm
  have hxu : x ∉ u := fun hx => hno ((f.zone_some x j).mpr hx)
  have hxw : x ∉ w := fun hx => hW x hx (Finset.mem_insert_self _ _)
  refine ⟨topper u v w, topper_class (f.sep hjk) hUW hVW (f.equal j k) hcard, ?_, ?_, ?_⟩
  · intro t hts
    have htw : t ∉ w := fun hm =>
      hW t hm (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (List.mem_toFinset.mpr hts)))
    cases ht : f.eval o t with
    | none =>
      have hta : t ∉ a := exterior_avoids_emitted ⟨z,hza⟩ ht
      have htuv : t ∉ u ∪ v := he ▸ hta
      simp [topper, htuv, htw]
    | some b =>
      have hb : b = a := hu b ⟨t,hts,ht⟩
      have hta : t ∈ a := by
        obtain ⟨_, _, htm⟩ := f.eval_some o ht
        exact hb ▸ htm
      have htuv : t ∈ u ∪ v := he ▸ hta
      have hpred : topper u v w t = some (u ∪ v) := by simp [topper, htuv]
      exact hpred.trans (congrArg some (he.symm.trans hb.symm))
  · intro hxm
    have hxuv : x ∈ u ∪ v := he ▸ hxm
    have hxg : topper u v w x = some a := by simp [topper, hxuv, he]
    apply score_one_of_unique _ _ hxg
    intro l hel hxl
    rcases emits_topper hel with ha' | hb'
    · exact ha'.trans he.symm
    · exact False.elim ((Finset.mem_union.mp (hb' ▸ hxl)).elim hxu hxw)
  · intro hxm
    have hxuv : x ∉ u ∪ v := he ▸ hxm
    simp [topper, hxuv, hxw]

theorem all_star_witness (s : List Nat) (t : Hyp)
    (ht : ∀ z ∈ s, t z = none) (x : Nat) :
    ∃ h, IsTriangle h ∧ Consistent s t h ∧ h x = none := by
  let E : Label := insert x s.toFinset
  let b := E.sup id + 1
  have above {j : Nat} (hj : b ≤ j) : j ∉ E := by
    intro hm
    have hz : j ≤ E.sup id := Finset.le_sup (f := id) hm
    exact Nat.not_lt_of_ge hz (Nat.lt_of_lt_of_le (Nat.lt_succ_self (E.sup id)) hj)
  let u : Label := {b}
  let v : Label := {b + 1}
  let w : Label := {b + 2}
  have h01 : b ≠ b+1 := Nat.ne_of_lt (Nat.lt_succ_self b)
  have h02 : b ≠ b+2 := Nat.ne_of_lt
    (Nat.lt_trans (Nat.lt_succ_self b) (Nat.lt_succ_self (b+1)))
  have h12 : b+1 ≠ b+2 := Nat.ne_of_lt (Nat.lt_succ_self (b+1))
  have hun (z : Nat) (hz : z ∈ E) : topper u v w z = none := by
    have h0 : z ≠ b := fun h => above (j := b) (le_refl _) (h ▸ hz)
    have h1 : z ≠ b+1 := fun h => above (Nat.le_add_right b 1) (h ▸ hz)
    have h2 : z ≠ b+2 := fun h => above (Nat.le_add_right b 2) (h ▸ hz)
    simp [topper, u, v, w, h0, h1, h2]
  refine ⟨topper u v w, topper_class ?_ ?_ ?_ ?_ ?_, ?_, ?_⟩
  · change Disjoint ({b} : Label) {b+1}
    exact Finset.disjoint_singleton_left.mpr (fun hm => h01 (Finset.mem_singleton.mp hm))
  · change Disjoint ({b} : Label) {b+2}
    exact Finset.disjoint_singleton_left.mpr (fun hm => h02 (Finset.mem_singleton.mp hm))
  · change Disjoint ({b+1} : Label) {b+2}
    exact Finset.disjoint_singleton_left.mpr (fun hm => h12 (Finset.mem_singleton.mp hm))
  · simp [u,v]
  · simp [v,w]
  · intro z hz
    rw [ht z hz]
    exact hun z (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hz))
  · exact hun x (Finset.mem_insert_self _ _)

private theorem seen_emitted {s : List Nat} {t h : Hyp} {a : Label}
    (hc : Consistent s t h) (ha : Seen s t a) : Emits h a := by
  obtain ⟨z, hz, hza⟩ := ha
  exact ⟨z, (hc z hz).trans hza⟩

private theorem two_seen_agreement (f g : Frame) (o p : Orient) (s : List Nat)
    (hc : Consistent s (f.eval o) (g.eval p)) {a b : Label} (hab : a ≠ b)
    (ha : Seen s (f.eval o) a) (hb : Seen s (f.eval o) b) (x : Nat) :
    (f.zone x = none ∨ ∃ z ∈ s, f.zone x = f.zone z) →
    g.eval p x = f.eval o x := by
  have hfa : Emits (f.eval o) a := seen_emitted (fun _ _ => rfl) ha
  have hfb : Emits (f.eval o) b := seen_emitted (fun _ _ => rfl) hb
  obtain ⟨i, hi⟩ := emits_is_name hfa
  obtain ⟨j, hj⟩ := emits_is_name hfb
  obtain ⟨i', hi'⟩ := emits_is_name (seen_emitted hc ha)
  obtain ⟨j', hj'⟩ := emits_is_name (seen_emitted hc hb)
  have hij : i' ≠ j' := by
    intro h
    exact hab (hi'.trans ((congrArg g.name h).trans hj'.symm))
  rintro (he | ⟨z, hzs, hxz⟩)
  · have hfaExt := exterior_avoids_emitted hfa ((f.eval_none o x).mpr he)
    have hfbExt := exterior_avoids_emitted hfb ((f.eval_none o x).mpr he)
    have he' := g.absent_two_implies_exterior hij (hi' ▸ hfaExt) (hj' ▸ hfbExt)
    rw [(g.eval_none p x).mpr he', (f.eval_none o x).mpr he]
  · have ha₁ : x ∈ g.name i' ↔ x ∈ f.name i := by rw [← hi', ← hi]
    have ha₂ : z ∈ f.name i ↔ z ∈ g.name i' := by rw [← hi, ← hi']
    have hb₁ : x ∈ g.name j' ↔ x ∈ f.name j := by rw [← hj', ← hj]
    have hb₂ : z ∈ f.name j ↔ z ∈ g.name j' := by rw [← hj, ← hj']
    have hxzA : x ∈ f.name i ↔ z ∈ f.name i := by
      rw [f.name_membership, f.name_membership, hxz]
    have hxzB : x ∈ f.name j ↔ z ∈ f.name j := by
      rw [f.name_membership, f.name_membership, hxz]
    have hz' := g.label_bits_injective hij (ha₁.trans (hxzA.trans ha₂))
      (hb₁.trans (hxzB.trans hb₂))
    exact (g.eval_eq_of_zone_eq p hz').trans ((hc z hzs).trans
      (f.eval_eq_of_zone_eq o hxz).symm)

theorem all_minimizers_correct (f : Frame) (o : Orient) (s : List Nat) {g : Hyp}
    (x : Nat) (hg : Minimizes s (f.eval o) g x)
    (hx : f.zone x = none ∨ ∃ z ∈ s, f.zone x = f.zone z) :
    g x = f.eval o x := by
  classical
  obtain ⟨hgC, hcons, hmin⟩ := hg
  by_cases htwo : ∃ a b : Label, a ≠ b ∧ Seen s (f.eval o) a ∧ Seen s (f.eval o) b
  · obtain ⟨a,b,hab,ha,hb⟩ := htwo
    obtain ⟨f',o',rfl⟩ := hgC
    exact two_seen_agreement f f' o o' s hcons hab ha hb x hx
  · by_cases hone : ∃ a : Label, Seen s (f.eval o) a
    · obtain ⟨a,ha⟩ := hone
      have hu (b : Label) (hb : Seen s (f.eval o) b) : b = a := by
        by_contra hne
        exact htwo ⟨b,a,hne,hb,ha⟩
      obtain ⟨w, hw, hwc, hinside, houtside⟩ := one_seen_witness f o s ha hu x
      have hga : Emits g a := seen_emitted hcons ha
      have hout (hm : x ∉ a) : g x = none := by
        have hh := hmin w hw hwc
        rw [(score_eq_zero w x).mpr (houtside hm)] at hh
        exact (score_eq_zero g x).mp (Nat.eq_zero_of_le_zero hh)
      have hin (hm : x ∈ a) : g x = some a := by
        have hn : g x ≠ none := by
          obtain ⟨f',o',rfl⟩ := hgC
          intro he
          exact exterior_avoids_emitted hga he hm
        have hh := hmin w hw hwc
        rw [hinside hm] at hh
        exact score_at_most_one_forces_label g x a hn hga hm hh
      rcases hx with he | ⟨z,hzs,hxz⟩
      · have hnone := (f.eval_none o x).mpr he
        rw [hnone]
        exact hout (exterior_avoids_emitted (seen_emitted (fun _ _ => rfl) ha) hnone)
      · cases hh : f.eval o z with
        | none =>
          have he' : f.eval o x = none := (f.eval_eq_of_zone_eq o hxz).trans hh
          exact (hout (exterior_avoids_emitted (seen_emitted (fun _ _ => rfl) ha) he')).trans
            he'.symm
        | some b =>
          have he' : f.eval o x = some b := (f.eval_eq_of_zone_eq o hxz).trans hh
          have hba : b = a := hu b ⟨z,hzs,hh⟩
          have hxa : x ∈ a := by
            obtain ⟨_, _, hm⟩ := f.eval_some o he'
            exact hba ▸ hm
          exact (hin hxa).trans ((congrArg some hba.symm).trans he'.symm)
    · have hstar (z : Nat) (hz : z ∈ s) : f.eval o z = none := by
        cases he : f.eval o z with
        | none => rfl
        | some b => exact False.elim (hone ⟨b,z,hz,he⟩)
      obtain ⟨w,hw,hwc,hwn⟩ := all_star_witness s (f.eval o) hstar x
      have hh := hmin w hw hwc
      rw [(score_eq_zero w x).mpr hwn] at hh
      have hgn := (score_eq_zero g x).mp (Nat.eq_zero_of_le_zero hh)
      rcases hx with he | ⟨z,hz,hxz⟩
      · exact hgn.trans ((f.eval_none o x).mpr he).symm
      · exact hgn.trans ((f.eval_eq_of_zone_eq o hxz).trans (hstar z hz)).symm

theorem error_only_in_unhit_cell (f : Frame) (o : Orient) (s : List Nat)
    {g : Hyp} (x : Nat) (hmin : Minimizes s (f.eval o) g x)
    (he : g x ≠ f.eval o x) :
    ∃ i, x ∈ f.cell i ∧ ∀ z ∈ s, z ∉ f.cell i := by
  cases hx : f.zone x with
  | none => exact False.elim (he (all_minimizers_correct f o s x hmin (Or.inl hx)))
  | some i =>
    refine ⟨i,(f.zone_some x i).mp hx, ?_⟩
    intro z hz hzc
    have heq := hx.trans ((f.zone_some z i).mpr hzc).symm
    exact he (all_minimizers_correct f o s x hmin (Or.inr ⟨z,hz,heq⟩))

end TriangleRegularization

#print axioms TriangleRegularization.Frame.name_eq_union
#print axioms TriangleRegularization.Frame.label_bits_injective
#print axioms TriangleRegularization.score_eq_zero
#print axioms TriangleRegularization.minimizer_exists
#print axioms TriangleRegularization.topper_class
#print axioms TriangleRegularization.one_seen_witness
#print axioms TriangleRegularization.all_star_witness
#print axioms TriangleRegularization.all_minimizers_correct
#print axioms TriangleRegularization.error_only_in_unhit_cell
