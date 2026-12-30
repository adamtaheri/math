import Port
import Exhaust

/- Kernel-verifiable rejection of any specified word of swaps.
   Rows and columns are functions. There is no machine packing or hash table. -/
namespace Dead
open Port
abbrev W := Fin 9
abbrev Board := W → W → Bool
abbrev Pair := W × W
def rel (B : Board) : Mat W := fun i j => B i j = true
def flip (a b i : W) := if i = a then b else if i = b then a else i
def mark (a b i j : W) := decide ((i = a ∧ j = b) ∨ (i = b ∧ j = a))
def row (B : Board) (a b i j : W) := B (flip a b i) j || mark a b i j
def col (B : Board) (a b i j : W) := B i (flip a b j) || mark a b i j
def word (l : List Pair) : Plan W := l.map (fun (a,b) => two a b)
def same (A B : Board) := (List.finRange 9).all fun i =>
  (List.finRange 9).all fun j => A i j == B i j

def blocked : Board → List Pair → Bool
  | _, [] => false
  | B, (a,b) :: l =>
    if a == b then false else
    if B a b || B b a then true else
    let r := row B a b
    let c := col B a b
    blocked r l && (same r c || blocked c l)

theorem sound {B : Board} {l : List Pair} (hc : clear (rel B))
    (pass : blocked B l = true) : ¬success (rel B) (word l) := by
  induction l generalizing B with
  | nil => contradiction
  | cons ab l ih =>
    intro hit
    obtain ⟨a,b⟩ := ab
    obtain ⟨g,hg,legal,tail⟩ := hit
    change Allowed (two a b) g at hg
    rw [blocked] at pass
    split at pass
    · contradiction
    rename_i diff
    have neq : a ≠ b := by simpa using diff
    obtain ⟨f,k⟩ := (swap_legal (rel B) neq hg).mp legal
    unfold rel at f k
    simp [f,k] at pass
    have p : ∀ i, g.p i = flip a b i := by
      obtain ⟨h1,h2,h3⟩ := swap_p neq hg
      intro i
      by_cases l : i = a
      · simp [flip,l,h1]
      by_cases r : i = b
      · subst i; simp [flip,h2,Ne.symm neq]
      · simp [flip,l,r,h3 i (by simp [two,l,r])]
    have u := swap_update hc legal neq hg
    have y : update (rel B) g = rel (row B a b) ∨ update (rel B) g = rel (col B a b) := by
      rcases u with h|h
      · left; rw [h]; funext i j; simp [rel,join,rowSwap,cross,row,mark,p]
      · right; rw [h]; funext i j; simp [rel,join,colSwap,cross,col,mark,p]
    have clean := clear_update (rel B) g
    rcases y with h|h
    · rw [h] at tail clean
      exact ih clean pass.1 tail
    · rw [h] at tail clean
      rcases pass.2 with e | v
      · have eq : row B a b = col B a b := by
          simp [same,List.all_eq_true] at e
          exact funext (fun i => funext (e i))
        rw [←eq] at tail clean
        exact ih clean pass.1 tail
      · exact ih clean v tail

def zero : Board := fun _ _ => false

theorem exclude {l : List Pair} (h : blocked zero l = true) (rest : Plan W) :
    ¬physical start (word l ++ rest) := by
  rw [from_empty]
  intro good
  have e : rel zero = fun _ _ => False := by funext i j; simp [rel,zero]
  rw [←e] at good
  exact sound (fun _ => by simp [rel,zero]) h (Exhaust.earlier good)

def k62 : List Pair := [(0,1),(2,3),(4,5),(6,7),(4,8),(0,2),(1,3),(5,6),
    (4,7),(8,5),(0,1),(2,3),(4,6),(7,8),(4,5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem prefix62 : blocked zero k62 = true := by decide +kernel
theorem dead62 (rest : Plan W) : ¬physical start (word k62 ++ rest) :=
  exclude prefix62 rest

#print axioms sound
#print axioms dead62
end Dead
