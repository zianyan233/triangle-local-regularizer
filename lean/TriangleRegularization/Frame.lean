module

public import Mathlib.Data.Finset.Card

@[expose] public section

namespace TriangleRegularization

abbrev Label := Finset Nat
abbrev Hyp := Nat → Option Label
abbrev Orient := (i : Fin 3) → { j : Fin 3 // j ≠ i }

structure Frame where
  cell : Fin 3 → Label
  sep : ∀ {i j}, i ≠ j → Disjoint (cell i) (cell j)
  equal : ∀ i j, (cell i).card = (cell j).card

/-- The three values of the fixed cell-index type, without finite-type enumeration. -/
theorem fin3_values (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases Fin.eq_zero_or_eq_succ i with hi | ⟨j, rfl⟩
  · exact Or.inl hi
  · rcases Fin.eq_zero_or_eq_succ j with hj | ⟨k, rfl⟩
    · subst j
      exact Or.inr (Or.inl (by decide))
    · rw [Fin.fin_one_eq_zero k]
      exact Or.inr (Or.inr (by decide))

private theorem all_fin3 {p : Fin 3 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) :
    ∀ i, p i := by
  intro i
  rcases fin3_values i with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

private theorem complement_pair :
    ∀ i j k l : Fin 3, j ≠ i → k ≠ i → j ≠ k → (l ≠ i ↔ l = j ∨ l = k) := by
  refine all_fin3 ?_ ?_ ?_ <;> refine all_fin3 ?_ ?_ ?_ <;>
    refine all_fin3 ?_ ?_ ?_ <;> refine all_fin3 ?_ ?_ ?_ <;> decide

namespace Frame

/-- The union of the two cells other than `i`. Explicit cases avoid a
finite-type instance and the general finite-index union machinery. -/
def name (f : Frame) (i : Fin 3) : Label :=
  if i = 0 then f.cell 1 ∪ f.cell 2 else
    if i = 1 then f.cell 0 ∪ f.cell 2 else f.cell 0 ∪ f.cell 1

private theorem mem_name_cells (f : Frame) (x : Nat) (i : Fin 3) :
    x ∈ f.name i ↔ ∃ j, j ≠ i ∧ x ∈ f.cell j := by
  have aux {a b c : Fin 3} (hb : b ≠ a) (hc : c ≠ a) (hbc : b ≠ c)
      (he : f.name a = f.cell b ∪ f.cell c) :
      x ∈ f.name a ↔ ∃ j, j ≠ a ∧ x ∈ f.cell j := by
    rw [he, Finset.mem_union]
    constructor
    · rintro (h | h)
      · exact ⟨b, hb, h⟩
      · exact ⟨c, hc, h⟩
    · rintro ⟨j, hj, hx⟩
      rcases (complement_pair a b c j hb hc hbc).mp hj with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hx
  rcases fin3_values i with rfl | rfl | rfl
  · exact aux (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) (by
      simp only [name, if_true])
  · exact aux (a := 1) (b := 0) (c := 2) (by decide) (by decide) (by decide) (by
      simp only [name, if_neg (show (1 : Fin 3) ≠ 0 by decide),
        if_true])
  · exact aux (a := 2) (b := 0) (c := 1) (by decide) (by decide) (by decide) (by
      simp only [name, if_neg (show (2 : Fin 3) ≠ 0 by decide),
        if_neg (show (2 : Fin 3) ≠ 1 by decide)])

noncomputable def zone (f : Frame) (x : Nat) : Option (Fin 3) := by
  classical
  exact if h : ∃ i, x ∈ f.cell i then some (Classical.choose h) else none

theorem zone_some (f : Frame) (x : Nat) (i : Fin 3) :
    f.zone x = some i ↔ x ∈ f.cell i := by
  classical
  unfold zone
  split
  · rename_i h
    constructor
    · intro he
      have hc := Option.some.inj he
      rw [← hc]
      exact Classical.choose_spec h
    · intro hx
      apply congrArg some
      by_contra hn
      exact Finset.disjoint_left.mp (f.sep hn) (Classical.choose_spec h) hx
  · rename_i h
    constructor
    · intro he
      cases he
    · intro hi
      exact False.elim (h ⟨i, hi⟩)

theorem zone_none (f : Frame) (x : Nat) :
    f.zone x = none ↔ ∀ i, x ∉ f.cell i := by
  constructor
  · intro h i hm
    have hm' := (f.zone_some x i).mpr hm
    rw [h] at hm'
    cases hm'
  · intro h
    cases he : f.zone x with
    | none => rfl
    | some i => exact False.elim (h i ((f.zone_some x i).mp he))

theorem name_membership (f : Frame) (x : Nat) (i : Fin 3) :
    x ∈ f.name i ↔ ∃ j, f.zone x = some j ∧ j ≠ i := by
  rw [mem_name_cells]
  constructor
  · rintro ⟨j, hne, hmem⟩
    exact ⟨j, (f.zone_some x j).mpr hmem, hne⟩
  · rintro ⟨j, hz, hne⟩
    exact ⟨j, hne, (f.zone_some x j).mp hz⟩

theorem name_eq_union (f : Frame) {i j k : Fin 3}
    (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k) :
    f.name i = f.cell j ∪ f.cell k := by
  ext x
  rw [mem_name_cells, Finset.mem_union]
  constructor
  · rintro ⟨a, ha, hx⟩
    rcases (complement_pair i j k a hji hki hjk).mp ha with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (ha | hb)
    · exact ⟨j, hji, ha⟩
    · exact ⟨k, hki, hb⟩

noncomputable def eval (f : Frame) (o : Orient) : Hyp :=
  fun x => (f.zone x).map (fun i => f.name (o i).val)

theorem eval_none (f : Frame) (o : Orient) (x : Nat) :
    f.eval o x = none ↔ f.zone x = none := by
  cases hz : f.zone x <;> simp [eval, hz]

theorem eval_some (f : Frame) (o : Orient) {x : Nat} {a : Label}
    (h : f.eval o x = some a) : ∃ i, a = f.name i ∧ x ∈ a := by
  cases hz : f.zone x with
  | none => simp [eval, hz] at h
  | some r =>
    have ha : f.name (o r).val = a := by simpa [eval, hz] using h
    refine ⟨(o r).val, ha.symm, ?_⟩
    rw [← ha]
    exact (f.name_membership x (o r).val).mpr ⟨r, hz, Ne.symm (o r).property⟩

theorem eval_eq_of_zone_eq (f : Frame) (o : Orient) {x y : Nat}
    (h : f.zone x = f.zone y) : f.eval o x = f.eval o y := by
  unfold eval
  rw [h]

private def bit (r : Option (Fin 3)) (i : Fin 3) : Bool :=
  match r with
  | none => false
  | some j => decide (j ≠ i)

private theorem bit_true (r : Option (Fin 3)) (i : Fin 3) :
    bit r i = true ↔ ∃ j, r = some j ∧ j ≠ i := by
  cases r <;> simp [bit]

private theorem bit_false_index {r i : Fin 3} (h : bit (some r) i = false) : r = i :=
  Decidable.byContradiction (of_decide_eq_false (show decide (r ≠ i) = false from h))

private theorem eq_index_of_bit_eq {a b i : Fin 3}
    (h : bit (some a) i = bit (some b) i) : a = i ↔ b = i := by
  constructor
  · rintro rfl
    exact bit_false_index (h.symm.trans (by simp [bit]))
  · rintro rfl
    exact bit_false_index (h.trans (by simp [bit]))

private theorem two_bits :
    ∀ (i j : Fin 3) (r t : Option (Fin 3)),
      i ≠ j → bit r i = bit t i → bit r j = bit t j → r = t := by
  intro i j r t hij hi hj
  cases r with
  | none =>
    cases t with
    | none => rfl
    | some t =>
      have hti : t = i := bit_false_index hi.symm
      have htj : t = j := bit_false_index hj.symm
      exact False.elim (hij (hti.symm.trans htj))
  | some r =>
    cases t with
    | none =>
      have hri : r = i := bit_false_index hi
      have hrj : r = j := bit_false_index hj
      exact False.elim (hij (hri.symm.trans hrj))
    | some t =>
      apply congrArg some
      by_cases hrt : r = t
      · exact hrt
      · have hri : r ≠ i := fun hr => hrt (hr.trans ((eq_index_of_bit_eq hi).mp hr).symm)
        have hti : t ≠ i := fun ht => hrt (((eq_index_of_bit_eq hi).mpr ht).trans ht.symm)
        have hrj : r ≠ j := fun hr => hrt (hr.trans ((eq_index_of_bit_eq hj).mp hr).symm)
        have htj : t ≠ j := fun ht => hrt (((eq_index_of_bit_eq hj).mpr ht).trans ht.symm)
        rcases (complement_pair i j r t (Ne.symm hij) hri (Ne.symm hrj)).mp hti with h | h
        · exact False.elim (htj h)
        · exact h.symm

private theorem eq_bool_of_iff {a b : Bool} (h : (a = true) ↔ (b = true)) :
    a = b := by
  cases a <;> cases b <;> simp_all

theorem label_bits_injective (f : Frame) {i j : Fin 3} {x y : Nat} (hne : i ≠ j)
    (h₁ : x ∈ f.name i ↔ y ∈ f.name i) (h₂ : x ∈ f.name j ↔ y ∈ f.name j) :
    f.zone x = f.zone y := by
  have M (z : Nat) (l : Fin 3) : z ∈ f.name l ↔ bit (f.zone z) l = true :=
    (f.name_membership z l).trans (bit_true (f.zone z) l).symm
  exact two_bits i j _ _ hne
    (eq_bool_of_iff ((M x i).symm.trans (h₁.trans (M y i))))
    (eq_bool_of_iff ((M x j).symm.trans (h₂.trans (M y j))))

theorem absent_two_implies_exterior (f : Frame) {i j : Fin 3} {x : Nat}
    (hne : i ≠ j) (ha : x ∉ f.name i) (hb : x ∉ f.name j) :
    f.zone x = none := by
  have N (l : Fin 3) (hn : x ∉ f.name l) : bit (f.zone x) l = bit none l := by
    change bit (f.zone x) l = false
    cases ht : bit (f.zone x) l
    · rfl
    · exact False.elim (hn ((f.name_membership x l).mpr ((bit_true _ _).mp ht)))
  exact two_bits i j _ _ hne (N i ha) (N j hb)

def tripleCell (u v w : Label) (i : Fin 3) : Label :=
  if i = 0 then u else if i = 1 then v else w

private theorem triple_zero (u v w : Label) : tripleCell u v w 0 = u := by
  simp only [tripleCell, if_true]

private theorem triple_one (u v w : Label) : tripleCell u v w 1 = v := by
  simp only [tripleCell, if_neg (show (1 : Fin 3) ≠ 0 by decide),
    if_true]

private theorem triple_two (u v w : Label) : tripleCell u v w 2 = w := by
  simp only [tripleCell, if_neg (show (2 : Fin 3) ≠ 0 by decide),
    if_neg (show (2 : Fin 3) ≠ 1 by decide)]

def fromCells (u v w : Label) (huv : Disjoint u v) (huw : Disjoint u w)
    (hvw : Disjoint v w) (hcu : u.card = v.card) (hcv : v.card = w.card) : Frame where
  cell := tripleCell u v w
  sep := by
    intro i j h
    rcases fin3_values i with rfl | rfl | rfl <;>
      rcases fin3_values j with rfl | rfl | rfl
    · exact (h rfl).elim
    · simpa only [triple_zero, triple_one] using huv
    · simpa only [triple_zero, triple_two] using huw
    · simpa only [triple_zero, triple_one] using huv.symm
    · exact (h rfl).elim
    · simpa only [triple_one, triple_two] using hvw
    · simpa only [triple_zero, triple_two] using huw.symm
    · simpa only [triple_one, triple_two] using hvw.symm
    · exact (h rfl).elim
  equal := by
    intro i j
    rcases fin3_values i with rfl | rfl | rfl <;>
      rcases fin3_values j with rfl | rfl | rfl
    · rfl
    · simpa only [triple_zero, triple_one] using hcu
    · simpa only [triple_zero, triple_two] using hcu.trans hcv
    · simpa only [triple_zero, triple_one] using hcu.symm
    · rfl
    · simpa only [triple_one, triple_two] using hcv
    · simpa only [triple_zero, triple_two] using (hcu.trans hcv).symm
    · simpa only [triple_one, triple_two] using hcv.symm
    · rfl

@[simp] theorem fromCells_zero (u v w : Label) (d₁ d₂ d₃ h₁ h₂) :
    (fromCells u v w d₁ d₂ d₃ h₁ h₂).cell 0 = u := by
  exact triple_zero u v w

@[simp] theorem fromCells_one (u v w : Label) (d₁ d₂ d₃ h₁ h₂) :
    (fromCells u v w d₁ d₂ d₃ h₁ h₂).cell 1 = v := by
  exact triple_one u v w

@[simp] theorem fromCells_two (u v w : Label) (d₁ d₂ d₃ h₁ h₂) :
    (fromCells u v w d₁ d₂ d₃ h₁ h₂).cell 2 = w := by
  exact triple_two u v w

end Frame

def IsTriangle (h : Hyp) : Prop := ∃ (f : Frame) (o : Orient), h = f.eval o

def Emits (h : Hyp) (a : Label) : Prop := ∃ x, h x = some a

theorem emits_is_name {f : Frame} {o : Orient} {a : Label}
    (ha : Emits (f.eval o) a) : ∃ i, a = f.name i := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨i, hi, _⟩ := f.eval_some o hx
  exact ⟨i,hi⟩

theorem exterior_avoids_emitted {f : Frame} {o : Orient} {a : Label} {x : Nat}
    (he : Emits (f.eval o) a) (hx : f.eval o x = none) : x ∉ a := by
  obtain ⟨i, rfl⟩ := emits_is_name he
  intro hmem
  obtain ⟨j, hz, _⟩ := (f.name_membership x i).mp hmem
  rw [(f.eval_none o x).mp hx] at hz
  cases hz

end TriangleRegularization
