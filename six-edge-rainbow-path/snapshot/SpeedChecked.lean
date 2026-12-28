import Speed
import SpeedProof00
import SpeedProof01
import SpeedProof02
import SpeedProof03
import SpeedProof04
import SpeedProof05
import SpeedProof06
import SpeedProof07
import SpeedProof08
import SpeedProof09
import SpeedProof10
import SpeedProof11
import SpeedProof12
import SpeedProof13
import SpeedProof14
import SpeedProof15
import SpeedProof16

namespace Rainbow6.Charge.Cert.Speed
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {col : V → V → C}

private theorem doneA0 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,3),(0,6,1),(0,4,7),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA0 Speed.empty

private theorem doneA1 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,6,1),(0,4,7),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA1 Speed.empty

private theorem doneA2 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,3),(0,6,1),(0,4,7),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA2 Speed.empty

private theorem doneA3 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,3,1),(5,1,2),(0,6,2),(0,4,7),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA3 Speed.empty

private theorem doneA4 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,6,2),(0,4,7),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA4 (Speed.next (doneA3 H) Speed.empty)

private theorem doneA5 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,3),(0,6,2),(0,4,7),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA5 Speed.empty

private theorem doneA6 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,3,1),(0,6,3),(0,4,7),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA6 Speed.empty

private theorem doneA7 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,3),(0,6,3),(0,4,7),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA7 Speed.empty

private theorem doneA8 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,1),(0,4,7),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA8 (Speed.next (doneA1 H) (Speed.next (doneA2 H) (Speed.next (doneA0 H) Speed.empty)))

private theorem doneA9 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,8,[(6,8,4),(6,7,2),(0,6,1),(0,5,7),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA9 Speed.empty

private theorem doneA10 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,5,3),(0,6,3),(0,5,7),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA10 Speed.empty

private theorem doneA11 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,4,2),(0,6,3),(0,5,7),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA11 Speed.empty

private theorem doneA12 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(6,7,2),(0,6,4),(0,5,7),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA12 Speed.empty

private theorem doneA13 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,1),(0,5,7),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA13 (Speed.next (doneA9 H) Speed.empty)

private theorem doneA14 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,4),(0,5,7),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA14 (Speed.next (doneA12 H) Speed.empty)

private theorem doneA15 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,4,2),(0,4,7),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA15 Speed.empty

private theorem doneA16 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(1,7,4),(0,4,7),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA16 Speed.empty

private theorem doneA17 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,5,2),(0,4,7),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA17 Speed.empty

private theorem doneA18 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,1,2),(0,5,3),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA18 Speed.empty

private theorem doneA19 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(6,7,2),(0,5,7),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA19 Speed.empty

private theorem doneA20 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(4,0,7),(5,0,1),(5,1,2),(0,7,3),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA20 Speed.empty

private theorem doneA21 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,0,1),(5,1,2),(0,7,3),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA21 (Speed.next (doneA20 H) Speed.empty)

private theorem doneA22 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,3,1),(5,1,2),(0,7,3),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA22 Speed.empty

private theorem doneA23 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,7,[(7,8,6),(5,2,6),(0,7,3),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA23 Speed.empty

private theorem doneA24 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(1,5,2),(5,3,1),(0,7,3),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA24 Speed.empty

private theorem doneA25 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(1,4,2),(5,3,1),(0,7,3),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA25 Speed.empty

private theorem doneA26 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,7,[(1,8,4),(5,3,1),(0,7,3),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA26 Speed.empty

private theorem doneA27 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(1,7,4),(5,3,1),(0,7,3),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA27 Speed.empty

private theorem doneA28 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,1,6),(0,7,3),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA28 Speed.empty

private theorem doneA29 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,1,2),(0,7,3),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA29 (Speed.next (doneA21 H) (Speed.next (doneA22 H) Speed.empty))

private theorem doneA30 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,3,1),(0,7,3),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA30 (Speed.next (doneA25 H) (Speed.next (doneA24 H) (Speed.next (doneA27 H) (Speed.next (doneA26 H) Speed.empty))))

private theorem doneA31 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,2,0),(0,7,3),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA31 Speed.empty

private theorem doneA32 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,2,6),(0,7,3),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA32 (Speed.next (doneA23 H) Speed.empty)

private theorem doneA33 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,3,0),(0,7,3),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA33 Speed.empty

private theorem doneA34 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(0,5,3),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA34 (Speed.next (doneA18 H) Speed.empty)

private theorem doneA35 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,5,7),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA35 (Speed.next (doneA19 H) Speed.empty)

private theorem doneA36 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,4,7),(0,6,4),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA36 (Speed.next (doneA15 H) (Speed.next (doneA17 H) (Speed.next (doneA16 H) Speed.empty)))

private theorem doneA37 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,8,[(0,4,7),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA37 (Speed.next (doneA8 H) (Speed.next (doneA4 H) (Speed.next (doneA5 H) (Speed.next (doneA7 H) (Speed.next (doneA6 H) Speed.empty)))))

private theorem doneA38 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,8,[(0,5,7),(0,3,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA38 (Speed.next (doneA13 H) (Speed.next (doneA11 H) (Speed.next (doneA10 H) (Speed.next (doneA14 H) Speed.empty))))

private theorem doneA39 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,3),(0,6,1),(0,3,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA39 Speed.empty

private theorem doneA40 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,6,1),(0,3,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA40 Speed.empty

private theorem doneA41 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,3),(0,6,1),(0,3,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA41 Speed.empty

private theorem doneA42 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,3,1),(5,1,2),(0,6,2),(0,3,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA42 Speed.empty

private theorem doneA43 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,6,2),(0,3,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA43 (Speed.next (doneA42 H) Speed.empty)

private theorem doneA44 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,3),(0,6,2),(0,3,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA44 Speed.empty

private theorem doneA45 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,3,1),(0,6,3),(0,3,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA45 Speed.empty

private theorem doneA46 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,3),(0,6,3),(0,3,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA46 Speed.empty

private theorem doneA47 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,1),(0,3,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA47 (Speed.next (doneA40 H) (Speed.next (doneA41 H) (Speed.next (doneA39 H) Speed.empty)))

private theorem doneA48 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,3,1),(5,1,2),(0,5,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA48 Speed.empty

private theorem doneA49 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(6,2,3),(5,6,2),(0,5,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA49 Speed.empty

private theorem doneA50 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(6,2,0),(5,6,2),(0,5,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA50 Speed.empty

private theorem doneA51 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,6,2),(0,5,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA51 (Speed.next (doneA50 H) (Speed.next (doneA49 H) Speed.empty))

private theorem doneA52 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,1,2),(0,5,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA52 (Speed.next (doneA48 H) Speed.empty)

private theorem doneA53 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,2,0),(0,5,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA53 Speed.empty

private theorem doneA54 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,8,[(1,3,4),(6,8,2),(6,7,4),(0,6,1),(0,5,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA54 Speed.empty

private theorem doneA55 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(6,7,4),(0,6,1),(0,5,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA55 (Speed.next (doneA54 H) Speed.empty)

private theorem doneA56 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,3,4),(0,6,2),(0,5,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA56 Speed.empty

private theorem doneA57 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,5,3),(0,6,2),(0,5,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA57 Speed.empty

private theorem doneA58 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,4,7),(0,6,2),(0,5,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA58 Speed.empty

private theorem doneA59 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(1,7,3),(0,6,2),(0,5,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA59 Speed.empty

private theorem doneA60 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,3,1),(0,6,3),(0,5,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA60 Speed.empty

private theorem doneA61 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,6,3),(0,5,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA61 Speed.empty

private theorem doneA62 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,0),(0,6,3),(0,5,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA62 Speed.empty

private theorem doneA63 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(5,7,2),(0,6,3),(0,5,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA63 Speed.empty

private theorem doneA64 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,2),(0,5,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA64 (Speed.next (doneA56 H) (Speed.next (doneA58 H) (Speed.next (doneA57 H) (Speed.next (doneA59 H) Speed.empty))))

private theorem doneA65 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,3),(0,5,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA65 (Speed.next (doneA61 H) (Speed.next (doneA62 H) (Speed.next (doneA60 H) (Speed.next (doneA63 H) Speed.empty))))

private theorem doneA66 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,2,3),(0,7,2),(5,0,1),(0,6,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA66 Speed.empty

private theorem doneA67 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(0,7,2),(5,0,1),(0,6,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA67 (Speed.next (doneA66 H) Speed.empty)

private theorem doneA68 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,3,1),(5,0,7),(0,6,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA68 Speed.empty

private theorem doneA69 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(5,0,7),(0,6,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA69 Speed.empty

private theorem doneA70 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,0),(5,0,7),(0,6,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA70 Speed.empty

private theorem doneA71 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(5,7,2),(5,0,7),(0,6,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA71 Speed.empty

private theorem doneA72 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(3,0,1),(5,1,3),(0,6,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA72 Speed.empty

private theorem doneA73 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(3,0,7),(5,1,3),(0,6,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA73 Speed.empty

private theorem doneA74 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(3,5,1),(5,1,3),(0,6,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA74 Speed.empty

private theorem doneA75 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(1,3,4),(6,7,1),(5,3,1),(0,6,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA75 Speed.empty

private theorem doneA76 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(6,7,1),(5,3,1),(0,6,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA76 (Speed.next (doneA75 H) Speed.empty)

private theorem doneA77 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,0,7),(0,6,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA77 (Speed.next (doneA69 H) (Speed.next (doneA70 H) (Speed.next (doneA68 H) (Speed.next (doneA71 H) Speed.empty))))

private theorem doneA78 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,3,1),(0,6,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA78 (Speed.next (doneA76 H) Speed.empty)

private theorem doneA79 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,0,1),(0,6,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA79 (Speed.next (doneA67 H) Speed.empty)

private theorem doneA80 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,1,3),(0,6,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA80 (Speed.next (doneA72 H) (Speed.next (doneA73 H) (Speed.next (doneA74 H) Speed.empty)))

private theorem doneA81 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,6,0),(0,6,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA81 Speed.empty

private theorem doneA82 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,8,[(0,3,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA82 (Speed.next (doneA47 H) (Speed.next (doneA43 H) (Speed.next (doneA44 H) (Speed.next (doneA46 H) (Speed.next (doneA45 H) Speed.empty)))))

private theorem doneA83 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,8,[(0,5,7),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA83 (Speed.next (doneA55 H) (Speed.next (doneA64 H) (Speed.next (doneA65 H) Speed.empty)))

private theorem doneA84 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(0,6,3),(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA84 (Speed.next (doneA79 H) (Speed.next (doneA77 H) (Speed.next (doneA80 H) (Speed.next (doneA78 H) (Speed.next (doneA81 H) Speed.empty)))))

private theorem doneA85 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,8,[(6,8,4),(6,7,2),(0,6,1),(0,3,7),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA85 Speed.empty

private theorem doneA86 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,5,3),(0,6,3),(0,3,7),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA86 Speed.empty

private theorem doneA87 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,4,2),(0,6,3),(0,3,7),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA87 Speed.empty

private theorem doneA88 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(6,7,2),(0,6,4),(0,3,7),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA88 Speed.empty

private theorem doneA89 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,1),(0,3,7),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA89 (Speed.next (doneA85 H) Speed.empty)

private theorem doneA90 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,4),(0,3,7),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA90 (Speed.next (doneA88 H) Speed.empty)

private theorem doneA91 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,8,[(1,3,4),(6,8,2),(6,7,4),(0,6,1),(0,4,7),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA91 Speed.empty

private theorem doneA92 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(6,7,4),(0,6,1),(0,4,7),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA92 (Speed.next (doneA91 H) Speed.empty)

private theorem doneA93 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,3,4),(0,6,2),(0,4,7),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA93 Speed.empty

private theorem doneA94 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,5,3),(0,6,2),(0,4,7),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA94 Speed.empty

private theorem doneA95 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,4,6),(0,6,2),(0,4,7),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA95 Speed.empty

private theorem doneA96 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(1,7,3),(0,6,2),(0,4,7),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA96 Speed.empty

private theorem doneA97 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,3,1),(0,6,3),(0,4,7),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA97 Speed.empty

private theorem doneA98 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,6,3),(0,4,7),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA98 Speed.empty

private theorem doneA99 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,0),(0,6,3),(0,4,7),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA99 Speed.empty

private theorem doneA100 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(5,7,2),(0,6,3),(0,4,7),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA100 Speed.empty

private theorem doneA101 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,2),(0,4,7),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA101 (Speed.next (doneA93 H) (Speed.next (doneA95 H) (Speed.next (doneA94 H) (Speed.next (doneA96 H) Speed.empty))))

private theorem doneA102 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,3),(0,4,7),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA102 (Speed.next (doneA98 H) (Speed.next (doneA99 H) (Speed.next (doneA97 H) (Speed.next (doneA100 H) Speed.empty))))

private theorem doneA103 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(1,7,3),(3,7,6),(0,3,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA103 Speed.empty

private theorem doneA104 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(3,5,1),(0,3,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA104 Speed.empty

private theorem doneA105 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(3,6,1),(0,3,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA105 Speed.empty

private theorem doneA106 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(3,7,6),(0,3,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA106 (Speed.next (doneA103 H) Speed.empty)

private theorem doneA107 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(3,7,1),(0,3,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA107 Speed.empty

private theorem doneA108 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(3,6,6),(0,3,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA108 Speed.empty

private theorem doneA109 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,5,3),(0,3,7),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA109 Speed.empty

private theorem doneA110 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,4,2),(0,3,7),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA110 Speed.empty

private theorem doneA111 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,3,1),(0,4,7),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA111 Speed.empty

private theorem doneA112 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,4,7),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA112 Speed.empty

private theorem doneA113 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,0),(0,4,7),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA113 Speed.empty

private theorem doneA114 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(5,7,2),(0,4,7),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA114 Speed.empty

private theorem doneA115 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,3,1),(1,3,4),(0,7,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA115 Speed.empty

private theorem doneA116 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,3,1),(1,4,2),(0,7,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA116 Speed.empty

private theorem doneA117 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(4,0,1),(1,5,2),(0,7,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA117 Speed.empty

private theorem doneA118 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(4,0,7),(1,5,2),(0,7,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA118 Speed.empty

private theorem doneA119 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,7,[(4,8,1),(1,5,2),(0,7,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA119 Speed.empty

private theorem doneA120 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(6,2,6),(1,6,4),(0,7,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA120 Speed.empty

private theorem doneA121 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(6,3,6),(1,6,4),(0,7,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA121 Speed.empty

private theorem doneA122 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨10,7,[(8,9,5),(1,8,4),(0,7,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA122 Speed.empty

private theorem doneA123 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨10,7,[(8,9,0),(1,8,4),(0,7,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA123 Speed.empty

private theorem doneA124 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,7,[(8,0,1),(1,8,4),(0,7,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA124 Speed.empty

private theorem doneA125 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,7,[(8,2,0),(1,8,4),(0,7,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA125 Speed.empty

private theorem doneA126 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,7,[(8,2,6),(1,8,4),(0,7,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA126 Speed.empty

private theorem doneA127 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(1,3,4),(0,7,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA127 (Speed.next (doneA115 H) Speed.empty)

private theorem doneA128 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(1,6,4),(0,7,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA128 (Speed.next (doneA120 H) (Speed.next (doneA121 H) Speed.empty))

private theorem doneA129 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(1,5,2),(0,7,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA129 (Speed.next (doneA117 H) (Speed.next (doneA118 H) (Speed.next (doneA119 H) Speed.empty)))

private theorem doneA130 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,7,[(1,8,4),(0,7,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA130 (Speed.next (doneA124 H) (Speed.next (doneA125 H) (Speed.next (doneA126 H) (Speed.next (doneA123 H) (Speed.next (doneA122 H) Speed.empty)))))

private theorem doneA131 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(1,4,2),(0,7,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA131 (Speed.next (doneA116 H) Speed.empty)

private theorem doneA132 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(1,3,5),(0,7,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA132 Speed.empty

private theorem doneA133 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(0,7,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA133 (Speed.next (doneA127 H) (Speed.next (doneA132 H) (Speed.next (doneA131 H) (Speed.next (doneA129 H) (Speed.next (doneA128 H) (Speed.next (doneA130 H) Speed.empty))))))

private theorem doneA134 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,4,7),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA134 (Speed.next (doneA112 H) (Speed.next (doneA113 H) (Speed.next (doneA111 H) (Speed.next (doneA114 H) Speed.empty))))

private theorem doneA135 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(0,3,4),(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA135 (Speed.next (doneA104 H) (Speed.next (doneA105 H) (Speed.next (doneA108 H) (Speed.next (doneA107 H) (Speed.next (doneA106 H) Speed.empty)))))

private theorem doneA136 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(0,6,3),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA136 (Speed.next (doneA135 H) (Speed.next (doneA110 H) (Speed.next (doneA109 H) (Speed.next (doneA134 H) (Speed.next (doneA133 H) Speed.empty)))))

private theorem doneA137 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,8,[(0,3,7),(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA137 (Speed.next (doneA89 H) (Speed.next (doneA87 H) (Speed.next (doneA86 H) (Speed.next (doneA90 H) Speed.empty))))

private theorem doneA138 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(0,5,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA138 (Speed.next (doneA137 H) (Speed.next (doneA92 H) (Speed.next (doneA101 H) (Speed.next (doneA102 H) (Speed.next (doneA136 H) Speed.empty)))))

private theorem doneA139 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(0,4,6),(0,2,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA139 (Speed.next (doneA82 H) (Speed.next (doneA52 H) (Speed.next (doneA53 H) (Speed.next (doneA51 H) (Speed.next (doneA83 H) (Speed.next (doneA84 H) Speed.empty))))))

private theorem doneA140 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,3),(0,6,1),(0,4,7),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA140 Speed.empty

private theorem doneA141 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,6,1),(0,4,7),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA141 Speed.empty

private theorem doneA142 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,3),(0,6,1),(0,4,7),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA142 Speed.empty

private theorem doneA143 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,3,1),(5,1,2),(0,6,2),(0,4,7),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA143 Speed.empty

private theorem doneA144 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,6,2),(0,4,7),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA144 (Speed.next (doneA143 H) Speed.empty)

private theorem doneA145 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,3),(0,6,2),(0,4,7),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA145 Speed.empty

private theorem doneA146 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,3,1),(0,6,3),(0,4,7),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA146 Speed.empty

private theorem doneA147 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,3),(0,6,3),(0,4,7),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA147 Speed.empty

private theorem doneA148 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,1),(0,4,7),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA148 (Speed.next (doneA141 H) (Speed.next (doneA142 H) (Speed.next (doneA140 H) Speed.empty)))

private theorem doneA149 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,8,[(6,8,4),(6,7,2),(0,6,1),(0,5,7),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA149 Speed.empty

private theorem doneA150 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,5,3),(0,6,3),(0,5,7),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA150 Speed.empty

private theorem doneA151 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,4,2),(0,6,3),(0,5,7),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA151 Speed.empty

private theorem doneA152 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(6,7,2),(0,6,4),(0,5,7),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA152 Speed.empty

private theorem doneA153 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,1),(0,5,7),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA153 (Speed.next (doneA149 H) Speed.empty)

private theorem doneA154 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,4),(0,5,7),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA154 (Speed.next (doneA152 H) Speed.empty)

private theorem doneA155 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,4,2),(0,4,7),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA155 Speed.empty

private theorem doneA156 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(1,7,4),(0,4,7),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA156 Speed.empty

private theorem doneA157 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,5,2),(0,4,7),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA157 Speed.empty

private theorem doneA158 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,1,2),(0,5,3),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA158 Speed.empty

private theorem doneA159 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(6,7,2),(0,5,7),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA159 Speed.empty

private theorem doneA160 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(4,0,7),(5,0,1),(5,1,2),(0,7,3),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA160 Speed.empty

private theorem doneA161 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,0,1),(5,1,2),(0,7,3),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA161 (Speed.next (doneA160 H) Speed.empty)

private theorem doneA162 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,3,1),(5,1,2),(0,7,3),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA162 Speed.empty

private theorem doneA163 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,7,[(7,8,5),(5,2,5),(0,7,3),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA163 Speed.empty

private theorem doneA164 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(1,5,2),(5,3,1),(0,7,3),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA164 Speed.empty

private theorem doneA165 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(1,4,2),(5,3,1),(0,7,3),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA165 Speed.empty

private theorem doneA166 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,7,[(1,8,4),(5,3,1),(0,7,3),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA166 Speed.empty

private theorem doneA167 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(1,7,4),(5,3,1),(0,7,3),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA167 Speed.empty

private theorem doneA168 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,1,5),(0,7,3),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA168 Speed.empty

private theorem doneA169 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,1,2),(0,7,3),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA169 (Speed.next (doneA161 H) (Speed.next (doneA162 H) Speed.empty))

private theorem doneA170 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,3,1),(0,7,3),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA170 (Speed.next (doneA165 H) (Speed.next (doneA164 H) (Speed.next (doneA167 H) (Speed.next (doneA166 H) Speed.empty))))

private theorem doneA171 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,2,0),(0,7,3),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA171 Speed.empty

private theorem doneA172 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,2,5),(0,7,3),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA172 (Speed.next (doneA163 H) Speed.empty)

private theorem doneA173 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,3,0),(0,7,3),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA173 Speed.empty

private theorem doneA174 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(0,5,3),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA174 (Speed.next (doneA158 H) Speed.empty)

private theorem doneA175 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,5,7),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA175 (Speed.next (doneA159 H) Speed.empty)

private theorem doneA176 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,4,7),(0,6,4),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA176 (Speed.next (doneA155 H) (Speed.next (doneA157 H) (Speed.next (doneA156 H) Speed.empty)))

private theorem doneA177 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,8,[(0,4,7),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA177 (Speed.next (doneA148 H) (Speed.next (doneA144 H) (Speed.next (doneA145 H) (Speed.next (doneA147 H) (Speed.next (doneA146 H) Speed.empty)))))

private theorem doneA178 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,8,[(0,5,7),(0,2,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA178 (Speed.next (doneA153 H) (Speed.next (doneA151 H) (Speed.next (doneA150 H) (Speed.next (doneA154 H) Speed.empty))))

private theorem doneA179 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,3),(0,6,1),(0,2,7),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA179 Speed.empty

private theorem doneA180 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,6,1),(0,2,7),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA180 Speed.empty

private theorem doneA181 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,3),(0,6,1),(0,2,7),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA181 Speed.empty

private theorem doneA182 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,3,1),(5,1,2),(0,6,2),(0,2,7),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA182 Speed.empty

private theorem doneA183 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,6,2),(0,2,7),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA183 (Speed.next (doneA182 H) Speed.empty)

private theorem doneA184 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,3),(0,6,2),(0,2,7),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA184 Speed.empty

private theorem doneA185 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,3,1),(0,6,3),(0,2,7),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA185 Speed.empty

private theorem doneA186 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,3),(0,6,3),(0,2,7),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA186 Speed.empty

private theorem doneA187 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,1),(0,2,7),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA187 (Speed.next (doneA180 H) (Speed.next (doneA181 H) (Speed.next (doneA179 H) Speed.empty)))

private theorem doneA188 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,2,3),(5,3,1),(0,5,2),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA188 Speed.empty

private theorem doneA189 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,1,3),(5,3,1),(0,5,2),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA189 Speed.empty

private theorem doneA190 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,2,5),(5,3,1),(0,5,2),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA190 Speed.empty

private theorem doneA191 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,6,1),(0,5,2),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA191 Speed.empty

private theorem doneA192 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,2,5),(0,5,2),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA192 Speed.empty

private theorem doneA193 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,3,1),(0,5,2),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA193 (Speed.next (doneA189 H) (Speed.next (doneA188 H) (Speed.next (doneA190 H) Speed.empty)))

private theorem doneA194 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,2,6),(0,5,2),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA194 Speed.empty

private theorem doneA195 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,3,0),(0,5,2),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA195 Speed.empty

private theorem doneA196 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,2,0),(0,5,2),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA196 Speed.empty

private theorem doneA197 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(6,7,3),(0,6,1),(0,5,7),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA197 Speed.empty

private theorem doneA198 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,6,2),(0,5,7),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA198 Speed.empty

private theorem doneA199 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,3),(0,6,2),(0,5,7),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA199 Speed.empty

private theorem doneA200 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,8,[(6,8,1),(6,7,3),(0,6,4),(0,5,7),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA200 Speed.empty

private theorem doneA201 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,4),(0,5,7),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA201 (Speed.next (doneA200 H) Speed.empty)

private theorem doneA202 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,1),(0,5,7),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA202 (Speed.next (doneA197 H) Speed.empty)

private theorem doneA203 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,0,3),(5,1,2),(0,6,2),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA203 Speed.empty

private theorem doneA204 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,0,7),(5,1,2),(0,6,2),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA204 Speed.empty

private theorem doneA205 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,2,3),(5,1,2),(0,6,2),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA205 Speed.empty

private theorem doneA206 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,1,2),(5,7,1),(0,6,2),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA206 Speed.empty

private theorem doneA207 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,7,1),(0,6,2),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA207 (Speed.next (doneA206 H) Speed.empty)

private theorem doneA208 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,1,3),(0,6,2),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA208 Speed.empty

private theorem doneA209 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,2,3),(0,6,2),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA209 Speed.empty

private theorem doneA210 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,1,2),(0,6,2),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA210 (Speed.next (doneA203 H) (Speed.next (doneA204 H) (Speed.next (doneA205 H) Speed.empty)))

private theorem doneA211 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,8,[(0,2,7),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA211 (Speed.next (doneA187 H) (Speed.next (doneA183 H) (Speed.next (doneA184 H) (Speed.next (doneA186 H) (Speed.next (doneA185 H) Speed.empty)))))

private theorem doneA212 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,8,[(0,5,7),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA212 (Speed.next (doneA202 H) (Speed.next (doneA198 H) (Speed.next (doneA199 H) (Speed.next (doneA201 H) Speed.empty))))

private theorem doneA213 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(0,5,2),(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA213 (Speed.next (doneA196 H) (Speed.next (doneA192 H) (Speed.next (doneA194 H) (Speed.next (doneA195 H) (Speed.next (doneA193 H) (Speed.next (doneA191 H) Speed.empty))))))

private theorem doneA214 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,8,[(6,8,4),(6,7,2),(0,6,1),(0,2,7),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA214 Speed.empty

private theorem doneA215 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,5,3),(0,6,3),(0,2,7),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA215 Speed.empty

private theorem doneA216 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,4,2),(0,6,3),(0,2,7),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA216 Speed.empty

private theorem doneA217 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(6,7,2),(0,6,4),(0,2,7),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA217 Speed.empty

private theorem doneA218 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,1),(0,2,7),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA218 (Speed.next (doneA214 H) Speed.empty)

private theorem doneA219 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,4),(0,2,7),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA219 (Speed.next (doneA217 H) Speed.empty)

private theorem doneA220 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(0,7,3),(4,6,1),(0,4,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA220 Speed.empty

private theorem doneA221 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(0,2,3),(4,6,1),(0,4,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA221 Speed.empty

private theorem doneA222 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(0,6,4),(4,6,6),(0,4,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA222 Speed.empty

private theorem doneA223 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(4,2,5),(0,4,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA223 Speed.empty

private theorem doneA224 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(4,6,1),(0,4,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA224 (Speed.next (doneA221 H) (Speed.next (doneA220 H) Speed.empty))

private theorem doneA225 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(4,2,6),(0,4,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA225 Speed.empty

private theorem doneA226 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(4,2,0),(0,4,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA226 Speed.empty

private theorem doneA227 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(4,6,6),(0,4,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA227 (Speed.next (doneA222 H) Speed.empty)

private theorem doneA228 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(6,7,3),(0,6,1),(0,4,7),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA228 Speed.empty

private theorem doneA229 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,6,2),(0,4,7),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA229 Speed.empty

private theorem doneA230 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,3),(0,6,2),(0,4,7),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA230 Speed.empty

private theorem doneA231 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,8,[(6,8,1),(6,7,3),(0,6,4),(0,4,7),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA231 Speed.empty

private theorem doneA232 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,4),(0,4,7),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA232 (Speed.next (doneA231 H) Speed.empty)

private theorem doneA233 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,1),(0,4,7),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA233 (Speed.next (doneA228 H) Speed.empty)

private theorem doneA234 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(2,7,0),(0,2,3),(0,6,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA234 Speed.empty

private theorem doneA235 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(2,7,4),(0,2,3),(0,6,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA235 Speed.empty

private theorem doneA236 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(2,6,4),(0,2,3),(0,6,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA236 Speed.empty

private theorem doneA237 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(2,4,5),(0,2,3),(0,6,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA237 Speed.empty

private theorem doneA238 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,2,7),(0,6,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA238 Speed.empty

private theorem doneA239 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,3),(0,2,7),(0,6,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA239 Speed.empty

private theorem doneA240 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,4,7),(0,6,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA240 Speed.empty

private theorem doneA241 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,3),(0,4,7),(0,6,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA241 Speed.empty

private theorem doneA242 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(5,1,3),(4,0,7),(0,7,3),(0,6,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA242 Speed.empty

private theorem doneA243 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(2,5,3),(4,1,2),(0,7,3),(0,6,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA243 Speed.empty

private theorem doneA244 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨10,7,[(2,9,3),(4,8,6),(0,7,3),(0,6,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA244 Speed.empty

private theorem doneA245 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(4,0,7),(0,7,3),(0,6,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA245 (Speed.next (doneA242 H) Speed.empty)

private theorem doneA246 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,7,[(4,8,6),(0,7,3),(0,6,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA246 (Speed.next (doneA244 H) Speed.empty)

private theorem doneA247 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,7,[(4,8,2),(0,7,3),(0,6,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA247 Speed.empty

private theorem doneA248 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(4,6,6),(0,7,3),(0,6,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA248 Speed.empty

private theorem doneA249 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(4,1,2),(0,7,3),(0,6,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA249 (Speed.next (doneA243 H) Speed.empty)

private theorem doneA250 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(4,7,2),(0,7,3),(0,6,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA250 Speed.empty

private theorem doneA251 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(4,2,0),(0,7,3),(0,6,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA251 Speed.empty

private theorem doneA252 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,4,7),(0,6,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA252 (Speed.next (doneA240 H) (Speed.next (doneA241 H) Speed.empty))

private theorem doneA253 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,2,7),(0,6,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA253 (Speed.next (doneA238 H) (Speed.next (doneA239 H) Speed.empty))

private theorem doneA254 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(0,2,3),(0,6,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA254 (Speed.next (doneA237 H) (Speed.next (doneA236 H) (Speed.next (doneA234 H) (Speed.next (doneA235 H) Speed.empty))))

private theorem doneA255 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(0,4,2),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA255 (Speed.next (doneA226 H) (Speed.next (doneA223 H) (Speed.next (doneA225 H) (Speed.next (doneA224 H) (Speed.next (doneA227 H) Speed.empty)))))

private theorem doneA256 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,8,[(0,2,7),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA256 (Speed.next (doneA218 H) (Speed.next (doneA216 H) (Speed.next (doneA215 H) (Speed.next (doneA219 H) Speed.empty))))

private theorem doneA257 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,8,[(0,4,7),(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA257 (Speed.next (doneA233 H) (Speed.next (doneA229 H) (Speed.next (doneA230 H) (Speed.next (doneA232 H) Speed.empty))))

private theorem doneA258 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(0,5,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA258 (Speed.next (doneA256 H) (Speed.next (doneA255 H) (Speed.next (doneA257 H) (Speed.next (doneA254 H) (Speed.next (doneA253 H) (Speed.next (doneA252 H) (Speed.next (doneA245 H) (Speed.next (doneA249 H) (Speed.next (doneA251 H) (Speed.next (doneA248 H) (Speed.next (doneA250 H) (Speed.next (doneA247 H) (Speed.next (doneA246 H) Speed.empty)))))))))))))

private theorem doneA259 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(0,4,6),(0,3,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA259 (Speed.next (doneA211 H) (Speed.next (doneA213 H) (Speed.next (doneA212 H) (Speed.next (doneA210 H) (Speed.next (doneA208 H) (Speed.next (doneA209 H) (Speed.next (doneA207 H) Speed.empty)))))))

private theorem doneA260 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,3),(0,6,1),(0,3,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA260 Speed.empty

private theorem doneA261 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,6,1),(0,3,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA261 Speed.empty

private theorem doneA262 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,3),(0,6,1),(0,3,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA262 Speed.empty

private theorem doneA263 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,3,1),(5,1,2),(0,6,2),(0,3,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA263 Speed.empty

private theorem doneA264 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,6,2),(0,3,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA264 (Speed.next (doneA263 H) Speed.empty)

private theorem doneA265 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,3),(0,6,2),(0,3,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA265 Speed.empty

private theorem doneA266 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,3,1),(0,6,3),(0,3,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA266 Speed.empty

private theorem doneA267 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,3),(0,6,3),(0,3,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA267 Speed.empty

private theorem doneA268 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,1),(0,3,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA268 (Speed.next (doneA261 H) (Speed.next (doneA262 H) (Speed.next (doneA260 H) Speed.empty)))

private theorem doneA269 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,3,1),(5,1,2),(0,5,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA269 Speed.empty

private theorem doneA270 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(6,2,3),(5,6,2),(0,5,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA270 Speed.empty

private theorem doneA271 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(6,2,0),(5,6,2),(0,5,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA271 Speed.empty

private theorem doneA272 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,6,2),(0,5,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA272 (Speed.next (doneA271 H) (Speed.next (doneA270 H) Speed.empty))

private theorem doneA273 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,1,2),(0,5,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA273 (Speed.next (doneA269 H) Speed.empty)

private theorem doneA274 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,2,0),(0,5,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA274 Speed.empty

private theorem doneA275 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,8,[(1,3,4),(6,8,2),(6,7,4),(0,6,1),(0,5,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA275 Speed.empty

private theorem doneA276 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(6,7,4),(0,6,1),(0,5,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA276 (Speed.next (doneA275 H) Speed.empty)

private theorem doneA277 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,3,4),(0,6,2),(0,5,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA277 Speed.empty

private theorem doneA278 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,5,3),(0,6,2),(0,5,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA278 Speed.empty

private theorem doneA279 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,4,7),(0,6,2),(0,5,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA279 Speed.empty

private theorem doneA280 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(1,7,3),(0,6,2),(0,5,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA280 Speed.empty

private theorem doneA281 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,3,1),(0,6,3),(0,5,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA281 Speed.empty

private theorem doneA282 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,6,3),(0,5,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA282 Speed.empty

private theorem doneA283 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,0),(0,6,3),(0,5,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA283 Speed.empty

private theorem doneA284 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(5,7,2),(0,6,3),(0,5,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA284 Speed.empty

private theorem doneA285 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,2),(0,5,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA285 (Speed.next (doneA277 H) (Speed.next (doneA279 H) (Speed.next (doneA278 H) (Speed.next (doneA280 H) Speed.empty))))

private theorem doneA286 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,3),(0,5,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA286 (Speed.next (doneA282 H) (Speed.next (doneA283 H) (Speed.next (doneA281 H) (Speed.next (doneA284 H) Speed.empty))))

private theorem doneA287 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,2,3),(0,7,2),(5,0,1),(0,6,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA287 Speed.empty

private theorem doneA288 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(0,7,2),(5,0,1),(0,6,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA288 (Speed.next (doneA287 H) Speed.empty)

private theorem doneA289 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,3,1),(5,0,7),(0,6,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA289 Speed.empty

private theorem doneA290 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(5,0,7),(0,6,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA290 Speed.empty

private theorem doneA291 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,0),(5,0,7),(0,6,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA291 Speed.empty

private theorem doneA292 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(5,7,2),(5,0,7),(0,6,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA292 Speed.empty

private theorem doneA293 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(3,0,1),(5,1,3),(0,6,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA293 Speed.empty

private theorem doneA294 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(3,0,7),(5,1,3),(0,6,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA294 Speed.empty

private theorem doneA295 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(3,5,1),(5,1,3),(0,6,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA295 Speed.empty

private theorem doneA296 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(1,3,4),(6,7,1),(5,3,1),(0,6,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA296 Speed.empty

private theorem doneA297 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(6,7,1),(5,3,1),(0,6,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA297 (Speed.next (doneA296 H) Speed.empty)

private theorem doneA298 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,0,7),(0,6,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA298 (Speed.next (doneA290 H) (Speed.next (doneA291 H) (Speed.next (doneA289 H) (Speed.next (doneA292 H) Speed.empty))))

private theorem doneA299 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,3,1),(0,6,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA299 (Speed.next (doneA297 H) Speed.empty)

private theorem doneA300 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,0,1),(0,6,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA300 (Speed.next (doneA288 H) Speed.empty)

private theorem doneA301 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,1,3),(0,6,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA301 (Speed.next (doneA293 H) (Speed.next (doneA294 H) (Speed.next (doneA295 H) Speed.empty)))

private theorem doneA302 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,6,0),(0,6,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA302 Speed.empty

private theorem doneA303 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,8,[(0,3,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA303 (Speed.next (doneA268 H) (Speed.next (doneA264 H) (Speed.next (doneA265 H) (Speed.next (doneA267 H) (Speed.next (doneA266 H) Speed.empty)))))

private theorem doneA304 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,8,[(0,5,7),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA304 (Speed.next (doneA276 H) (Speed.next (doneA285 H) (Speed.next (doneA286 H) Speed.empty)))

private theorem doneA305 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(0,6,3),(0,2,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA305 (Speed.next (doneA300 H) (Speed.next (doneA298 H) (Speed.next (doneA301 H) (Speed.next (doneA299 H) (Speed.next (doneA302 H) Speed.empty)))))

private theorem doneA306 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,3),(0,6,1),(0,2,7),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA306 Speed.empty

private theorem doneA307 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,6,1),(0,2,7),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA307 Speed.empty

private theorem doneA308 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,3),(0,6,1),(0,2,7),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA308 Speed.empty

private theorem doneA309 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,3,1),(5,1,2),(0,6,2),(0,2,7),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA309 Speed.empty

private theorem doneA310 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,6,2),(0,2,7),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA310 (Speed.next (doneA309 H) Speed.empty)

private theorem doneA311 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,3),(0,6,2),(0,2,7),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA311 Speed.empty

private theorem doneA312 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,3,1),(0,6,3),(0,2,7),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA312 Speed.empty

private theorem doneA313 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,3),(0,6,3),(0,2,7),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA313 Speed.empty

private theorem doneA314 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,1),(0,2,7),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA314 (Speed.next (doneA307 H) (Speed.next (doneA308 H) (Speed.next (doneA306 H) Speed.empty)))

private theorem doneA315 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,2,3),(5,3,1),(0,5,2),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA315 Speed.empty

private theorem doneA316 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,1,3),(5,3,1),(0,5,2),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA316 Speed.empty

private theorem doneA317 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,2,6),(5,3,1),(0,5,2),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA317 Speed.empty

private theorem doneA318 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,6,1),(0,5,2),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA318 Speed.empty

private theorem doneA319 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,2,6),(0,5,2),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA319 Speed.empty

private theorem doneA320 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,3,1),(0,5,2),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA320 (Speed.next (doneA316 H) (Speed.next (doneA315 H) (Speed.next (doneA317 H) Speed.empty)))

private theorem doneA321 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,2,5),(0,5,2),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA321 Speed.empty

private theorem doneA322 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,3,0),(0,5,2),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA322 Speed.empty

private theorem doneA323 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(5,2,0),(0,5,2),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA323 Speed.empty

private theorem doneA324 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(6,7,3),(0,6,1),(0,5,7),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA324 Speed.empty

private theorem doneA325 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,6,2),(0,5,7),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA325 Speed.empty

private theorem doneA326 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,3),(0,6,2),(0,5,7),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA326 Speed.empty

private theorem doneA327 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,8,[(6,8,1),(6,7,3),(0,6,4),(0,5,7),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA327 Speed.empty

private theorem doneA328 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,4),(0,5,7),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA328 (Speed.next (doneA327 H) Speed.empty)

private theorem doneA329 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,1),(0,5,7),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA329 (Speed.next (doneA324 H) Speed.empty)

private theorem doneA330 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,0,3),(5,1,2),(0,6,2),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA330 Speed.empty

private theorem doneA331 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,0,7),(5,1,2),(0,6,2),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA331 Speed.empty

private theorem doneA332 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,2,3),(5,1,2),(0,6,2),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA332 Speed.empty

private theorem doneA333 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,1,2),(5,7,1),(0,6,2),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA333 Speed.empty

private theorem doneA334 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,7,1),(0,6,2),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA334 (Speed.next (doneA333 H) Speed.empty)

private theorem doneA335 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,1,3),(0,6,2),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA335 Speed.empty

private theorem doneA336 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,2,3),(0,6,2),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA336 Speed.empty

private theorem doneA337 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(5,1,2),(0,6,2),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA337 (Speed.next (doneA330 H) (Speed.next (doneA331 H) (Speed.next (doneA332 H) Speed.empty)))

private theorem doneA338 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,8,[(0,2,7),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA338 (Speed.next (doneA314 H) (Speed.next (doneA310 H) (Speed.next (doneA311 H) (Speed.next (doneA313 H) (Speed.next (doneA312 H) Speed.empty)))))

private theorem doneA339 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,8,[(0,5,7),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA339 (Speed.next (doneA329 H) (Speed.next (doneA325 H) (Speed.next (doneA326 H) (Speed.next (doneA328 H) Speed.empty))))

private theorem doneA340 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(0,5,2),(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA340 (Speed.next (doneA323 H) (Speed.next (doneA321 H) (Speed.next (doneA319 H) (Speed.next (doneA322 H) (Speed.next (doneA320 H) (Speed.next (doneA318 H) Speed.empty))))))

private theorem doneA341 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,8,[(1,3,4),(6,8,2),(6,7,4),(0,6,1),(0,2,7),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA341 Speed.empty

private theorem doneA342 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(6,7,4),(0,6,1),(0,2,7),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA342 (Speed.next (doneA341 H) Speed.empty)

private theorem doneA343 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,3,4),(0,6,2),(0,2,7),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA343 Speed.empty

private theorem doneA344 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,5,3),(0,6,2),(0,2,7),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA344 Speed.empty

private theorem doneA345 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,4,6),(0,6,2),(0,2,7),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA345 Speed.empty

private theorem doneA346 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(1,7,3),(0,6,2),(0,2,7),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA346 Speed.empty

private theorem doneA347 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,3,1),(0,6,3),(0,2,7),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA347 Speed.empty

private theorem doneA348 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,6,3),(0,2,7),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA348 Speed.empty

private theorem doneA349 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,0),(0,6,3),(0,2,7),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA349 Speed.empty

private theorem doneA350 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(5,7,2),(0,6,3),(0,2,7),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA350 Speed.empty

private theorem doneA351 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,2),(0,2,7),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA351 (Speed.next (doneA343 H) (Speed.next (doneA345 H) (Speed.next (doneA344 H) (Speed.next (doneA346 H) Speed.empty))))

private theorem doneA352 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,3),(0,2,7),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA352 (Speed.next (doneA348 H) (Speed.next (doneA349 H) (Speed.next (doneA347 H) (Speed.next (doneA350 H) Speed.empty))))

private theorem doneA353 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(6,7,3),(0,6,1),(0,3,7),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA353 Speed.empty

private theorem doneA354 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,6,2),(0,3,7),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA354 Speed.empty

private theorem doneA355 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,3),(0,6,2),(0,3,7),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA355 Speed.empty

private theorem doneA356 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,8,[(6,8,1),(6,7,3),(0,6,4),(0,3,7),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA356 Speed.empty

private theorem doneA357 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,4),(0,3,7),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA357 (Speed.next (doneA356 H) Speed.empty)

private theorem doneA358 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,6,1),(0,3,7),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA358 (Speed.next (doneA353 H) Speed.empty)

private theorem doneA359 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(2,4,6),(0,2,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA359 Speed.empty

private theorem doneA360 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(2,4,0),(0,2,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA360 Speed.empty

private theorem doneA361 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(2,7,0),(0,2,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA361 Speed.empty

private theorem doneA362 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(2,7,4),(0,2,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA362 Speed.empty

private theorem doneA363 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(2,6,4),(0,2,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA363 Speed.empty

private theorem doneA364 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,7,[(2,5,0),(0,2,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA364 Speed.empty

private theorem doneA365 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(2,7,6),(0,2,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA365 Speed.empty

private theorem doneA366 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,3,4),(0,2,7),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA366 Speed.empty

private theorem doneA367 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,5,3),(0,2,7),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA367 Speed.empty

private theorem doneA368 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(1,4,6),(0,2,7),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA368 Speed.empty

private theorem doneA369 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(1,7,3),(0,2,7),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA369 Speed.empty

private theorem doneA370 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,1,2),(0,3,7),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA370 Speed.empty

private theorem doneA371 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(5,2,3),(0,3,7),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA371 Speed.empty

private theorem doneA372 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,7,[(3,8,1),(5,1,3),(3,0,4),(0,7,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA372 Speed.empty

private theorem doneA373 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,1,3),(3,0,4),(0,7,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA373 (Speed.next (doneA372 H) Speed.empty)

private theorem doneA374 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,7,[(5,8,1),(3,0,4),(0,7,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA374 Speed.empty

private theorem doneA375 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,3,1),(3,0,4),(0,7,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA375 Speed.empty

private theorem doneA376 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,6,1),(3,0,4),(0,7,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA376 Speed.empty

private theorem doneA377 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(5,1,3),(3,0,7),(0,7,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA377 Speed.empty

private theorem doneA378 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,3,1),(3,1,4),(0,7,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA378 Speed.empty

private theorem doneA379 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(5,2,3),(3,1,4),(0,7,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA379 Speed.empty

private theorem doneA380 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨10,7,[(5,9,2),(3,8,0),(0,7,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA380 Speed.empty

private theorem doneA381 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,7,[(5,8,2),(3,8,0),(0,7,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA381 Speed.empty

private theorem doneA382 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,7,[(5,7,2),(3,8,0),(0,7,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA382 Speed.empty

private theorem doneA383 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,8,[(3,0,7),(0,7,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA383 (Speed.next (doneA377 H) Speed.empty)

private theorem doneA384 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(3,0,4),(0,7,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA384 (Speed.next (doneA373 H) (Speed.next (doneA375 H) (Speed.next (doneA376 H) (Speed.next (doneA374 H) Speed.empty))))

private theorem doneA385 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(3,6,4),(0,7,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA385 Speed.empty

private theorem doneA386 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,7,[(3,8,0),(0,7,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA386 (Speed.next (doneA382 H) (Speed.next (doneA381 H) (Speed.next (doneA380 H) Speed.empty)))

private theorem doneA387 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨9,7,[(3,8,4),(0,7,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA387 Speed.empty

private theorem doneA388 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(3,6,0),(0,7,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA388 Speed.empty

private theorem doneA389 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(3,1,6),(0,7,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA389 Speed.empty

private theorem doneA390 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,2,7),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA390 (Speed.next (doneA366 H) (Speed.next (doneA368 H) (Speed.next (doneA367 H) (Speed.next (doneA369 H) Speed.empty))))

private theorem doneA391 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨7,8,[(0,3,7),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA391 (Speed.next (doneA370 H) (Speed.next (doneA371 H) Speed.empty))

private theorem doneA392 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨8,7,[(0,7,3),(0,6,2),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA392 (Speed.next (doneA384 H) (Speed.next (doneA383 H) (Speed.next (doneA379 H) (Speed.next (doneA378 H) (Speed.next (doneA389 H) (Speed.next (doneA388 H) (Speed.next (doneA385 H) (Speed.next (doneA386 H) (Speed.next (doneA387 H) Speed.empty)))))))))

private theorem doneA393 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,8,[(0,3,7),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA393 (Speed.next (doneA358 H) (Speed.next (doneA354 H) (Speed.next (doneA355 H) (Speed.next (doneA357 H) Speed.empty))))

private theorem doneA394 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,8,[(0,2,7),(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA394 (Speed.next (doneA342 H) (Speed.next (doneA351 H) (Speed.next (doneA352 H) Speed.empty)))

private theorem doneA395 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(0,5,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA395 (Speed.next (doneA394 H) (Speed.next (doneA393 H) (Speed.next (doneA360 H) (Speed.next (doneA359 H) (Speed.next (doneA364 H) (Speed.next (doneA363 H) (Speed.next (doneA361 H) (Speed.next (doneA362 H) (Speed.next (doneA365 H) (Speed.next (doneA390 H) (Speed.next (doneA391 H) (Speed.next (doneA392 H) Speed.empty))))))))))))

private theorem doneA396 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,7,[(0,3,6),(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA396 (Speed.next (doneA338 H) (Speed.next (doneA340 H) (Speed.next (doneA339 H) (Speed.next (doneA337 H) (Speed.next (doneA335 H) (Speed.next (doneA336 H) (Speed.next (doneA334 H) Speed.empty)))))))

private theorem doneA397 (H : Minimal G col) : Unseen G col ⟨6,0⟩ ⟨6,6,[(0,4,5),(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩ :=
  check_sound H partA397 (Speed.next (doneA303 H) (Speed.next (doneA273 H) (Speed.next (doneA274 H) (Speed.next (doneA272 H) (Speed.next (doneA304 H) (Speed.next (doneA305 H) (Speed.next (doneA396 H) (Speed.next (doneA395 H) Speed.empty))))))))

theorem unseenA (H : Minimal G col) : Unseen G col ⟨6,0⟩ path5 :=
  check_sound H partA398 (Speed.next (doneA37 H) (Speed.next (doneA38 H) (Speed.next (doneA36 H) (Speed.next (doneA34 H) (Speed.next (doneA35 H) (Speed.next (doneA29 H) (Speed.next (doneA28 H) (Speed.next (doneA31 H) (Speed.next (doneA32 H) (Speed.next (doneA33 H) (Speed.next (doneA30 H) (Speed.next (doneA139 H) (Speed.next (doneA138 H) (Speed.next (doneA177 H) (Speed.next (doneA178 H) (Speed.next (doneA176 H) (Speed.next (doneA174 H) (Speed.next (doneA175 H) (Speed.next (doneA169 H) (Speed.next (doneA168 H) (Speed.next (doneA171 H) (Speed.next (doneA172 H) (Speed.next (doneA173 H) (Speed.next (doneA170 H) (Speed.next (doneA259 H) (Speed.next (doneA258 H) (Speed.next (doneA397 H) Speed.empty)))))))))))))))))))))))))))

#print axioms unseenA

private theorem doneB0 (H : Minimal G col) : Unseen G col ⟨5,4⟩ ⟨5,6,[(4,2,0),(4,0,5),(4,1,4),(0,1,0),(1,2,1),(2,3,2),(3,4,3)]⟩ :=
  check_sound H partB0 Speed.empty

private theorem doneB1 (H : Minimal G col) : Unseen G col ⟨5,4⟩ ⟨6,5,[(4,5,0),(4,1,4),(0,1,0),(1,2,1),(2,3,2),(3,4,3)]⟩ :=
  check_sound H partB1 Speed.empty

private theorem doneB2 (H : Minimal G col) : Unseen G col ⟨5,4⟩ ⟨6,6,[(4,5,1),(4,0,5),(4,2,4),(0,1,0),(1,2,1),(2,3,2),(3,4,3)]⟩ :=
  check_sound H partB2 Speed.empty

private theorem doneB3 (H : Minimal G col) : Unseen G col ⟨5,4⟩ ⟨5,6,[(4,1,5),(4,2,4),(0,1,0),(1,2,1),(2,3,2),(3,4,3)]⟩ :=
  check_sound H partB3 Speed.empty

theorem unseenB (H : Minimal G col) : Unseen G col ⟨5,4⟩ path4 :=
  check_sound H partB4 (Speed.next (doneB0 H) (Speed.next (doneB1 H) (Speed.next (doneB2 H) (Speed.next (doneB3 H) Speed.empty))))

#print axioms unseenB

private theorem doneC0 (H : Minimal G col) : Unseen G col ⟨5,5⟩ ⟨6,6,[(5,3,5),(5,0,4),(0,1,0),(1,2,1),(2,3,2),(3,4,3)]⟩ :=
  check_sound H partC0 Speed.empty

theorem unseenC (H : Minimal G col) : Unseen G col ⟨5,5⟩ pathC :=
  check_sound H partC1 (Speed.next (doneC0 H) Speed.empty)

#print axioms unseenC

theorem unseenD (H : Minimal G col) : Unseen G col ⟨4,1⟩ spoke :=
  check_sound H partD0 Speed.empty

#print axioms unseenD

end Rainbow6.Charge.Cert.Speed
