import Base

/-!
# Sharpness of the average-degree guarantee for 6 < d ≤ 7

The upper-bound theorem forces six edges for every average degree greater
than six. For the opposite direction, the Johnston–Rombach construction
in dimension six is 7-regular and has no rainbow path of length seven.
-/
namespace Rainbow6.Interval
open Finset
open Charge (Rainbow)

abbrev Point := Fin 6 → ZMod 2
abbrev Color := Option (Fin 6)

/-- The antipodal direction is indexed by `none`. -/
def direction : Color → Point
  | none => fun _ => 1
  | some i => fun j => if j = i then 1 else 0

lemma card_point : Fintype.card Point = 64 := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  decide

lemma card_color : Fintype.card Color = 7 := by
  rw [Fintype.card_option, Fintype.card_fin]

private lemma direction_ne : ∀ a, direction a ≠ 0 := by decide

private lemma direction_injective : Function.Injective direction := by decide

private lemma step_back (x : Point) (a : Color) : (x + direction a) + direction a = x := by
  funext i
  simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- In every coordinate there is exactly one coordinate flip and one
antipodal flip. -/
lemma sum_directions : ∑ a, direction a = 0 := by
  rw [Fintype.sum_option]
  funext i
  have he : (∑ j : Fin 6, direction (some j)) i =
      ∑ j : Fin 6, (if i = j then (1 : ZMod 2) else 0) :=
    map_sum (Pi.evalAddMonoidHom (fun _ : Fin 6 => ZMod 2) i)
      (fun j => direction (some j)) univ
  rw [Pi.add_apply, he, Fintype.sum_ite_eq i (fun _ => (1 : ZMod 2))]
  exact CharTwo.add_self_eq_zero (1 : ZMod 2)

private lemma seven_directions {xs : List Color} (hn : xs.Nodup) (hl : xs.length = 7) :
    (xs.map direction).sum = 0 := by
  have he : xs.toFinset = univ := eq_univ_of_card _ <|
    (List.toFinset_card_of_nodup hn).trans (hl.trans card_color.symm)
  rw [← List.sum_toFinset direction hn, he, sum_directions]

def graph : SimpleGraph Point where
  Adj x y := ∃ a : Color, x + direction a = y
  symm := ⟨by
    rintro x y ⟨a, ha⟩
    exact ⟨a, by rw [← ha, step_back]⟩⟩
  loopless := ⟨by
    rintro x ⟨a, ha⟩
    exact direction_ne a (add_left_cancel (ha.trans (add_zero x).symm))⟩

instance : DecidableRel graph.Adj := fun x y =>
  inferInstanceAs (Decidable (∃ a : Color, x + direction a = y))

noncomputable def color (x y : Point) : Color :=
  if h : ∃ a : Color, x + direction a = y then h.choose else none

private lemma step {x y : Point} (h : graph.Adj x y) : x + direction (color x y) = y := by
  unfold color
  change ∃ a : Color, x + direction a = y at h
  rw [dite_eq_left h]
  exact h.choose_spec

theorem regular (x : Point) : graph.degree x = 7 := by
  have neigh : graph.neighborFinset x = univ.image (fun c => x + direction c) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, mem_image, mem_univ, true_and]
    rfl
  have hi : Function.Injective (fun a : Color => x + direction a) :=
    fun _ _ e => direction_injective (add_left_cancel e)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neigh, card_image_of_injective _ hi,
    card_univ, card_color]

theorem seven_regular_example :
    Fintype.card Point = 64 ∧ graph.edgeFinset.card = 224 ∧
    (∀ x y z, graph.Adj x y → graph.Adj x z → color x y = color x z → y = z) ∧
    (∀ x y, graph.Adj x y → color x y = color y x) ∧
    (∀ a b c d e f g t, ¬ Rainbow graph color [a,b,c,d,e,f,g,t]) := by
  refine ⟨card_point, ?_, ?_, ?_, ?_⟩
  · have he := graph.sum_degrees_eq_twice_card_edges
    simp only [regular, sum_const, nsmul_eq_mul, Nat.cast_id, card_univ, card_point] at he
    omega
  · intro x y z hy hz h
    exact (step hy).symm.trans ((congrArg (fun t => x + direction t) h).trans (step hz))
  · intro x y h
    apply direction_injective
    apply add_left_cancel (a := y)
    rw [step h.symm]
    exact (congrArg (fun z => z + direction (color x y)) (step h).symm).trans (step_back _ _)
  · rintro a b c d e f g t ⟨hn, hw, hc⟩
    simp only [List.isChain_cons_cons] at hw
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,_⟩ := hw
    change [color a b, color b c, color c d, color d e, color e f, color f g, color g t].Nodup at hc
    have hd := seven_directions hc rfl
    have ha : a = t := by
      calc
        a = a + 0 := (add_zero _).symm
        _ = a + ([color a b, color b c, color c d, color d e,
            color e f, color f g, color g t].map direction).sum := by rw [hd]
        _ = t := by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            ← add_assoc, step h₁, step h₂, step h₃, step h₄, step h₅, step h₆, step h₇]
    exact (List.nodup_cons.mp hn).1 (by simp [ha])

#print axioms seven_regular_example
end Rainbow6.Interval

