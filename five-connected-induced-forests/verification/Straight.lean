import Edges

/-!
A crossing-free straight-line drawing of the graph in Graph.lean.
All coordinates and calculations are integral. An integer separating normal
gives disjointness of closed straight segments even over the reals, by linearity.
The explicit intersection statements here quantify over rational points, with
denominators cleared. No theorem about embeddings or drawing algorithms is used.

The certificate is a pair of coordinate vectors (31 bits per vertex), an
ordering of the edges by leftmost x, and three neighbours at each vertex.
The sweep skips a suffix only when its remaining edges are farther right than
the current edge. Among overlapping x-projections, the checker first excludes
adjacent edges, then tries the y-projections, then both supporting lines.
Each finite check uses kernel reduction. The subsequent lemmas derive
strict separation for all disjoint edges and the vertex and incidence claims.
-/
namespace Graph.Straight
set_option maxRecDepth 8192
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 72000

abbrev Edge := Nat × Nat

def x (v : Nat) := (0x14e517c02ca63b704dc56210980c41a14bd4c982dec57684f8d4890a988b241403865c263786e048b765c0a45e8281355a3ac2440f7284a8c859079146560f50cad02c6523d04eb0c850e536346175034a825c139405d05fce0c1d49de181ab1e82d9e097858793700b8271f813074bd0258980b047c4e9808e15e941230f220229fa160435e279086657c8148f0738219df5d060064630a798ad21a38d0543115faa84a7154a07329cda161c97342f72f9e052d4ae30a0a9e4a15d4095c306e0b3052d021a0afc865614c1678027adf9304badb110a9e97601405c51025989b804e1db2307dd2f08103cf6402e67d1b855864b10f1a8acc17f6b7d026f5f1785db5f580c3098801848ce2c2e032950592f4d70b9605d413363f5025d413a848719cf08fa26ae126aba5822e9dee04411f8e0881d1d414c5f6742242f9e060ff4780a8d06581a5bf200314f57a04ac239c074697ba2971872c51fa5c00a0f77f9149f9f8a2a582ee854ca5008b0cece116d467d02d0cb40458bf2ef0adf876f17016aa02d009440583db7b8a9f552b15238c9627b750bc584b4f20974069d15869e3a30e329c05ae9d140d81dc1e1b960a1236c105446aaf3238d3897f71aff100231e625b464020478c41415d184e606030b36408614d4bf0bfba32817c153fc330a7a345ce1d700d802b6d1a021dc239394ee46fb90020c9bbfa316eed57a2a88f61054778ce8a504468151778ca2b5e3f1457458b18b400f60173965302dc8f5005a2c7198b0cbaa6175aab962dae312c59899b70ad411071569866c28722d0c5a5894389b7df3f166f4b063193201c5c1b4660d8d136e1ba9bea236f036a46b166908d4429751b12fb3032157838644d3218c4c1d60186747ae30ed6edc6197f2f0c06ec5b17dcdf62334213d45d86a048d9032221a15d85a395d49346ff35cb8ca0d9541702dd042a07a3185184cdc8b1799d31619cfd829ac9e084e4a4728a6fbc7013a6d4462937f1305571a718b0f235c140945ae2a3fbcbc5851e940b0232b318429f3c30e6ab304debc9f8b7cebea1026926c2284f76c5624d5e09fa310e12a873ea23f9bebc4fd8c228afe450e152ddca235db878c781c3798e8222d61bbba09433eabe707cc9eb68e9937a11b904af62e394a9061d21e0886240eb19b99dfe1d31a8dc4e4944212a2919a1e79803c314d73e85dcda990cba971e1a090d1232221b005cfbba60d603b3019d00a22363c2d886f7ef4a0e272d281af92d72385a0d6874130e88d85ba761ed7577e37e9ad74616c63e0c98ef8312b45e242fbabe3877957208d52196711c25a502cfe33e479b08a491eda8b61aac15c477cdaba13b68257233368193df67380694b13c94b67e9f223861e73a6c4dca54e33b54a201f2c0c563881351a8e4a19f8c21c00000004000000044904710223a3d2084a886800000000 >>> (31*v)) &&& 2147483647
def y (v : Nat) := (0x3b9e85c07eb2c780dc96d101b302f603b8ca7408358fe80e7a39a01f0046203a8f65406fae3c00d3e9de01e2e4da038afcd806a220a80d769d00161c6bc02bb684008072d880dab6e6028d03fc044f469c06f35c0011aacdf024dcbba04938ab408a6470810cb24702303956039b705807230dd00d9d40901ae50c4036f859c06944ce80cc345c0196080e03e41114064ad200122a64c01fdc96404fdade0095b2d080e3ca35015cf77c058c901c0c1d00d0155f880028193d8055a364c0bf62060135c0420285a72a04c53064092b780011ae0ff0267a0760492a5a408a4a1f012ce52901d378a6041d89580b0965c017eea1d03b6aba20548626408c17bd012b225d026ab06404d88b64093d9c4011dba59024d85ce03e1b58c0792aa980e9fbb601d3680403c6014c07036a600dd068901bf2830043648500741d068139f004021af1c00532408809b105c80eb5b5c017adf1c076211c00e8e3ab81cd7a8303b1991c0789e13c0f007bb81f7de9d040c5aae08040dec0fd614601f24b3b0415c5b6080580380fc9fae01e6c0b203d1ade207331b540fa1c3081b3856703bea1be089b95801037c03025fef6f04d67cdc099af06412c74d28254de0004bfd60008e086b811ceb34022fee100457236608af880411666e502254ebc0441300a090a343810a48c7825e79a2049a09ba09fc6d681394322823f4da20423483408fbdfdc1234ca6822c9f4d04616b0e090a09a412a33a48242cca004a04c7c0917e1a411ed55102348b30049887440903e3b411b06008234115e043846a20845825812a32f50217751f051315ae099d428011f74fa82705d6704f35a3409e010f4135e7da8265d02f04dd038e0925da2c123cd58023fd6c5047b9f4a0904907411d3cbf8235d77904698aa4095ba7581195f9d0275f2de04b6f06a0a31206c13e9aff0246c66c0440a04606bcf2a40d3be9781cca0320387994e0693f6f40c7a3c38194919402ead90a0620ac800ccb54101adc37802ed2884063b6b100d2dccc81b6e6c303b469d007ecf7a00bfde8b81e95c9302a1e1ee04e0422c0c6312a80e8cc1101a3eeaa036d019007bad5000ff3ac901d05e6204f0d83c09a0eba014e335402b3ba7a056519280a9d77a016920ee02e9032c049baa800c66ff780ea93410219cada02ae42ac061042d81199582033ac71410e37cdc1ea8d1d840c483008e324c61263729c218454e05a0d1740bea3a7a181c5d502f8e6c385b593950cb665f8190215c430d80ea8512a0030b97422c111cdf7c28759850376a53b067a57d61adf0d88369c0c39ea584a84b4f76666e86df48c0dd35c1b03429d49a675dc3d30fdd45ef3ede8b53bc2c17dd82d234b26a9c3f46a6f89a059621479aec84ab10a484dd753810937fee319f486074b0c25e0000000000000000d732a24068d138816c472b00000000 >>> (31*v)) &&& 2147483647
def sorted : List Edge := [   (0, 4),(0, 5),(0, 6),(0, 8),(0, 26),(0, 27),(0, 48),(0, 49),(0, 50),(0, 52),
  (0, 70),(0, 71),(0, 179),(0, 180),(0, 185),(0, 204),(0, 206),(0, 207),(0, 223),(0, 224),
  (0, 229),(0, 248),(0, 250),(0, 251),(4, 5),(5, 6),(5, 7),(5, 19),(5, 23),(223, 224),
  (223, 229),(223, 231),(223, 232),(223, 233),(179, 180),(179, 185),(179, 187),(179, 188),(179, 189),(229, 251),
  (245, 251),(250, 251),(251, 252),(251, 253),(251, 256),(248, 250),(250, 252),(250, 263),(250, 264),(185, 207),
  (201, 207),(206, 207),(207, 208),(207, 209),(207, 212),(204, 206),(206, 208),(206, 219),(206, 220),(229, 231),
  (231, 232),(231, 234),(231, 235),(228, 229),(229, 230),(229, 234),(229, 245),(229, 246),(232, 233),(232, 235),
  (232, 236),(185, 187),(187, 188),(187, 190),(187, 191),(188, 189),(188, 191),(188, 192),(184, 185),(185, 186),
  (185, 190),(185, 201),(185, 202),(224, 233),(233, 236),(233, 237),(180, 189),(189, 192),(189, 193),(234, 235),
  (235, 236),(235, 238),(236, 237),(236, 238),(190, 191),(191, 192),(191, 194),(192, 193),(192, 194),(245, 253),
  (253, 254),(253, 256),(253, 257),(252, 256),(256, 257),(256, 260),(230, 234),(234, 238),(186, 190),(190, 194),
  (2, 224),(180, 224),(224, 225),(224, 227),(224, 237),(249, 252),(252, 260),(252, 262),(252, 263),(2, 180),
  (180, 181),(180, 183),(180, 193),(227, 237),(237, 238),(201, 209),(209, 210),(209, 212),(209, 213),(245, 246),
  (245, 254),(245, 255),(183, 193),(193, 194),(208, 212),(212, 213),(212, 216),(262, 263),(263, 264),(263, 266),
  (227, 238),(230, 238),(254, 257),(257, 258),(257, 260),(183, 194),(186, 194),(254, 255),(254, 258),(248, 264),
  (264, 265),(264, 266),(201, 202),(201, 210),(201, 211),(205, 208),(208, 216),(208, 218),(208, 219),(71, 248),
  (247, 248),(248, 265),(210, 213),(213, 214),(213, 216),(249, 260),(258, 260),(259, 260),(255, 258),(258, 259),
  (210, 211),(210, 214),(218, 219),(219, 220),(219, 222),(246, 255),(255, 259),(227, 230),(228, 230),(230, 240),
  (230, 241),(205, 216),(214, 216),(215, 216),(204, 220),(220, 221),(220, 222),(249, 262),(261, 262),(262, 266),
  (211, 214),(214, 215),(183, 186),(184, 186),(186, 196),(186, 197),(261, 266),(265, 266),(225, 227),(227, 239),
  (227, 240),(181, 183),(183, 195),(183, 196),(246, 259),(249, 259),(202, 211),(211, 215),(27, 204),(203, 204),
  (204, 221),(205, 218),(217, 218),(218, 222),(202, 215),(205, 215),(217, 222),(221, 222),(239, 240),(240, 241),
  (240, 244),(246, 249),(247, 249),(249, 261),(195, 196),(196, 197),(196, 200),(247, 265),(261, 265),(228, 241),
  (241, 242),(241, 244),(247, 261),(184, 197),(197, 198),(197, 200),(225, 239),(239, 243),(239, 244),(181, 195),
  (195, 199),(195, 200),(202, 205),(203, 205),(205, 217),(242, 244),(243, 244),(2, 246),(228, 246),(246, 247),
  (198, 200),(199, 200),(203, 221),(217, 221),(2, 202),(184, 202),(202, 203),(2, 228),(226, 228),(228, 242),
  (226, 242),(242, 243),(203, 217),(225, 243),(226, 243),(2, 184),(182, 184),(184, 198),(182, 198),(198, 199),
  (181, 199),(182, 199),(2, 225),(225, 226),(2, 181),(181, 182),(6, 8),(6, 22),(6, 23),(2, 226),
  (2, 182),(2, 247),(71, 247),(159, 247),(160, 247),(49, 50),(50, 52),(50, 66),(50, 67),(2, 203),
  (27, 203),(115, 203),(116, 203),(70, 71),(71, 72),(71, 73),(71, 85),(71, 89),(71, 159),(52, 53),
  (52, 54),(52, 65),(52, 66),(52, 70),(2, 91),(2, 92),(2, 97),(2, 116),(2, 118),(2, 119),
  (2, 135),(2, 136),(2, 141),(2, 160),(2, 162),(2, 163),(53, 70),(69, 70),(70, 73),(70, 79),
  (70, 83),(19, 23),(22, 23),(23, 24),(65, 66),(66, 67),(66, 68),(49, 67),(63, 67),(67, 68),
  (26, 27),(27, 28),(27, 29),(27, 41),(27, 45),(27, 115),(159, 160),(160, 162),(160, 176),(160, 177),
  (115, 116),(116, 118),(116, 132),(116, 133),(73, 76),(73, 83),(73, 84),(73, 85),(73, 86),(48, 49),
  (49, 51),(49, 63),(85, 86),(85, 89),(85, 90),(79, 83),(82, 83),(83, 84),(162, 163),(162, 164),
  (162, 175),(162, 176),(63, 68),(64, 68),(65, 68),(54, 65),(64, 65),(69, 79),(78, 79),(79, 82),
  (175, 176),(176, 177),(176, 178),(118, 119),(118, 120),(118, 131),(118, 132),(72, 89),(88, 89),(89, 90),
  (159, 177),(173, 177),(177, 178),(78, 82),(81, 82),(82, 84),(164, 175),(174, 175),(175, 178),(131, 132),
  (132, 133),(132, 134),(173, 178),(174, 178),(76, 86),(86, 87),(86, 90),(76, 84),(80, 84),(81, 84),
  (87, 90),(88, 90),(120, 131),(130, 131),(131, 134),(115, 133),(129, 133),(133, 134),(69, 78),(77, 78),
  (78, 81),(141, 163),(157, 163),(163, 164),(163, 165),(163, 168),(161, 174),(164, 174),(173, 174),(51, 63),
  (63, 64),(159, 173),(161, 173),(161, 164),(164, 168),(164, 172),(129, 134),(130, 134),(77, 81),(80, 81),
  (97, 119),(113, 119),(119, 120),(119, 121),(119, 124),(1, 159),(72, 159),(158, 159),(159, 161),(53, 69),
  (69, 75),(69, 77),(117, 120),(120, 124),(120, 128),(120, 130),(117, 130),(129, 130),(165, 168),(168, 169),
  (168, 172),(115, 129),(117, 129),(51, 64),(54, 64),(74, 76),(75, 76),(76, 80),(76, 87),(157, 165),
  (165, 166),(165, 169),(158, 161),(161, 171),(161, 172),(75, 77),(77, 80),(121, 124),(124, 125),(124, 128),
  (74, 87),(87, 88),(169, 172),(170, 172),(171, 172),(75, 80),(72, 88),(74, 88),(166, 169),(169, 170),
  (113, 121),(121, 122),(121, 125),(1, 115),(28, 115),(114, 115),(115, 117),(8, 22),(21, 22),(22, 24),
  (117, 128),(125, 128),(126, 128),(127, 128),(157, 166),(166, 167),(166, 170),(167, 170),(170, 171),(122, 125),
  (125, 126),(114, 117),(117, 127),(141, 157),(157, 158),(157, 167),(158, 171),(167, 171),(113, 122),(122, 123),
  (122, 126),(123, 126),(126, 127),(135, 136),(135, 141),(135, 143),(135, 144),(135, 145),(1, 72),(72, 74),
  (158, 167),(91, 92),(91, 97),(91, 99),(91, 100),(91, 101),(97, 113),(113, 114),(113, 123),(51, 54),
  (53, 54),(54, 58),(54, 62),(140, 141),(141, 142),(141, 143),(141, 146),(141, 158),(114, 127),(123, 127),
  (29, 41),(41, 42),(41, 45),(41, 46),(114, 123),(96, 97),(97, 98),(97, 99),(97, 102),(97, 114),
  (28, 45),(44, 45),(45, 46),(143, 144),(143, 146),(143, 147),(99, 100),(99, 102),(99, 103),(8, 26),
  (9, 26),(25, 26),(26, 29),(26, 35),(26, 39),(144, 145),(144, 147),(144, 148),(100, 101),(100, 103),
  (100, 104),(1, 75),(53, 75),(74, 75),(146, 147),(147, 148),(147, 150),(136, 145),(145, 148),(145, 149),
  (142, 146),(146, 150),(29, 32),(29, 39),(29, 40),(29, 42),(92, 101),(101, 104),(101, 105),(102, 103),
  (103, 104),(103, 106),(1, 158),(140, 158),(1, 74),(1, 53),(47, 53),(53, 55),(53, 58),(98, 102),
  (102, 106),(148, 149),(148, 150),(104, 105),(104, 106),(42, 46),(43, 46),(44, 46),(8, 9),(8, 10),
  (8, 21),(1, 114),(96, 114),(139, 150),(142, 150),(149, 150),(136, 149),(139, 149),(95, 106),(98, 106),
  (105, 106),(32, 42),(42, 43),(92, 105),(95, 105),(1, 28),(28, 30),(28, 44),(1, 136),(92, 136),
  (136, 137),(136, 139),(1, 92),(92, 93),(92, 95),(30, 44),(43, 44),(139, 142),(140, 142),(142, 152),
  (142, 153),(95, 98),(96, 98),(98, 108),(98, 109),(48, 51),(51, 61),(51, 62),(35, 39),(38, 39),
  (39, 40),(55, 58),(58, 59),(58, 62),(137, 139),(139, 151),(139, 152),(30, 43),(32, 43),(93, 95),
  (95, 107),(95, 108),(151, 152),(152, 153),(152, 156),(107, 108),(108, 109),(108, 112),(19, 24),(20, 24),
  (21, 24),(140, 153),(153, 154),(153, 156),(7, 19),(19, 20),(32, 40),(36, 40),(37, 40),(38, 40),
  (96, 109),(109, 110),(109, 112),(59, 62),(60, 62),(61, 62),(25, 35),(34, 35),(35, 38),(137, 151),
  (151, 155),(151, 156),(1, 140),(138, 140),(140, 154),(154, 156),(155, 156),(30, 32),(31, 32),(32, 36),
  (93, 107),(107, 111),(107, 112),(110, 112),(111, 112),(34, 38),(37, 38),(1, 96),(94, 96),(96, 110),
  (138, 154),(154, 155),(94, 110),(110, 111),(47, 55),(55, 56),(55, 59),(137, 155),(138, 155),(93, 111),
  (94, 111),(56, 59),(59, 60),(33, 37),(34, 37),(36, 37),(1, 137),(137, 138),(1, 30),(30, 31),
  (1, 93),(93, 94),(25, 34),(33, 34),(31, 36),(33, 36),(1, 138),(1, 94),(56, 60),(57, 60),
  (60, 61),(25, 33),(31, 33),(47, 56),(56, 57),(9, 25),(25, 31),(48, 61),(57, 61),(10, 21),
  (20, 21),(1, 47),(47, 48),(47, 57),(1, 31),(9, 31),(48, 57),(1, 3),(1, 4),(1, 9),
  (1, 48),(7, 20),(10, 20),(4, 48),(3, 9),(9, 10),(9, 11),(9, 14),(7, 10),(10, 14),
  (10, 18),(11, 14),(14, 15),(14, 18),(4, 7),(7, 17),(7, 18),(3, 11),(11, 12),(11, 15),
  (15, 18),(16, 18),(17, 18),(12, 15),(15, 16),(3, 12),(12, 13),(12, 16),(3, 4),(3, 13),
  (13, 16),(16, 17),(4, 17),(13, 17),(4, 13) ]

def left (e : Edge) := min (x e.1) (x e.2)
def right (e : Edge) := max (x e.1) (x e.2)
def orient (a b c : Nat) : Nat :=
  x a * y b + x b * y c + x c * y a


def strict (a b c d : Nat) : Bool :=
  decide (orient a b c < orient a c b) && decide (orient a b d < orient a d b) ||
  decide (orient a c b < orient a b c) && decide (orient a d b < orient a b d)
def good (a b c d : Nat) : Bool :=
  a == c || a == d || b == c || b == d ||
  decide (max (y a) (y b) < min (y c) (y d)) ||
  decide (max (y c) (y d) < min (y a) (y b)) ||
  strict a b c d || strict c d a b
def scan (e : Edge) : List Edge → Bool
 | [] => true
 | f :: fs => decide (right e < left f) || (good e.1 e.2 f.1 f.2 && scan e fs)

def check : Nat → List Edge → Bool
 | 0,_ => true
 | _,[] => true
 | n+1,e::es => scan e es && check n es
theorem check_all : check 795 sorted = true := by decide +kernel

def monotone : Nat → List Edge → Bool
  | _, [] => true
  | n, e::es => decide (n ≤ left e) && monotone (left e) es

theorem monotone_all : monotone 0 sorted = true := by decide +kernel
theorem count_all : sorted.length = 795 := by decide +kernel
theorem sorted_bits : pack sorted = edgeBits := by decide +kernel
theorem sorted_bounds : sorted.all validPair = true := by decide +kernel

theorem sorted_mem {a b : Nat} (h : (a,b) ∈ edges267) : (a,b) ∈ sorted := by
  have h' : (pack edges267).testBit (267*a+b) = true :=
    (pack_iff _ _).mpr ⟨(a,b),h,rfl⟩
  rw [packed_eq, ← sorted_bits] at h'
  obtain ⟨⟨u,v⟩,hm,he⟩ := (pack_iff _ _).mp h'
  change 267 * u + v = 267*a+b at he
  have hv : u < v ∧ v < 267 := by
    simpa [validPair] using List.all_eq_true.mp sorted_bounds (u,v) hm
  have hb := edge_bounds h
  have ha : u = a := by omega
  have hb' : v = b := by omega
  exact ha ▸ hb' ▸ hm

theorem monotone_le {n : Nat} {es : List Edge} (h : monotone n es = true)
    {e : Edge} (he : e ∈ es) : n ≤ left e := by
  induction es generalizing n with
  | nil => cases he
  | cons f fs ih =>
    simp only [monotone, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp he with rfl | hm
    · exact h.1
    · exact Nat.le_trans h.1 (ih h.2 hm)

def PairsOK (e f : Edge) : Prop :=
  right e < left f ∨ good e.1 e.2 f.1 f.2 = true

theorem scan_ok {e f : Edge} {n : Nat} {es : List Edge}
    (h : monotone n es = true) (hs : scan e es = true) (hf : f ∈ es) :
    PairsOK e f := by
  induction es generalizing n with
  | nil => cases hf
  | cons g gs ih =>
    simp only [monotone, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [scan, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases List.mem_cons.mp hf with rfl | hm
    · exact hs.imp_right And.left
    · rcases hs with hlt | hs
      · exact .inl (Nat.lt_of_lt_of_le hlt (monotone_le h.2 hm))
      · exact ih h.2 hs.2 hm

theorem check_ok {e f : Edge} {n : Nat} {es : List Edge} (hne : e ≠ f)
    (h : monotone n es = true) (hs : check es.length es = true)
    (he : e ∈ es) (hf : f ∈ es) :
    PairsOK e f ∨ PairsOK f e := by
  induction es generalizing n with
  | nil => cases he
  | cons g gs ih =>
    simp only [monotone, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.length_cons, check, Bool.and_eq_true] at hs
    rcases List.mem_cons.mp he with rfl | hm
    · rcases List.mem_cons.mp hf with rfl | hm'
      · exact False.elim (hne rfl)
      · exact .inl (scan_ok h.2 hs.1 hm')
    · rcases List.mem_cons.mp hf with rfl | hm'
      · exact .inr (scan_ok h.2 hs.1 hm)
      · exact ih h.2 hs.2 hm hm'

/-- Projection onto the integer vector (s,t). -/
def proj (s t : Int) (v : Nat) : Int := s * x v + t * y v

/-- The closed segments ab and cd are strictly separated by a line with
integer normal. Both endpoints of ab project strictly below both of cd. -/
def Separated (a b c d : Nat) : Prop :=
  ∃ s t : Int, proj s t a < proj s t c ∧ proj s t a < proj s t d ∧
    proj s t b < proj s t c ∧ proj s t b < proj s t d

theorem negproj (s t : Int) (v : Nat) : proj (-s) (-t) v = - proj s t v := by
  simp only [proj, Int.neg_mul]
  omega

theorem Separated.symm {a b c d : Nat} (h : Separated a b c d) : Separated c d a b := by
  obtain ⟨s,t,h1,h2,h3,h4⟩ := h
  refine ⟨-s,-t,?_⟩
  simp only [negproj]
  omega

theorem Separated.swapLeft {a b c d : Nat} (h : Separated a b c d) : Separated b a c d := by
  obtain ⟨s,t,h1,h2,h3,h4⟩ := h
  exact ⟨s,t,h3,h4,h1,h2⟩

theorem Separated.swapRight {a b c d : Nat} (h : Separated a b c d) : Separated a b d c := by
  obtain ⟨s,t,h1,h2,h3,h4⟩ := h
  exact ⟨s,t,h2,h1,h4,h3⟩

theorem xsep {a b c d : Nat}
    (h : max (x a) (x b) < min (x c) (x d)) : Separated a b c d := by
  refine ⟨1,0,?_⟩
  simp only [proj, Int.one_mul, Int.zero_mul]
  omega

theorem ysep {a b c d : Nat}
    (h : max (y a) (y b) < min (y c) (y d)) : Separated a b c d := by
  refine ⟨0,1,?_⟩
  simp only [proj, Int.one_mul, Int.zero_mul]
  omega

theorem orient_eq (a b c : Nat) :
    (orient a b c : Int) - (orient a c b : Int) =
      (x a : Int) * y b - (x b : Int) * y a +
      proj ((y a : Int) - y b) ((x b : Int) - x a) c := by
  simp only [orient, proj, Int.natCast_add, Int.natCast_mul, Int.sub_mul]
  rw [Int.mul_comm (y a : Int) (x c), Int.mul_comm (y b : Int) (x c)]
  omega

theorem strict_sep {a b c d : Nat} (h : strict a b c d = true) : Separated a b c d := by
  let s := (y a : Int) - y b
  let t := (x b : Int) - x a
  have ha := orient_eq a b a
  have hb := orient_eq a b b
  have hc := orient_eq a b c
  have hd := orient_eq a b d
  have ea : orient a b a = orient a a b := by unfold orient; omega
  simp only [strict, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · refine ⟨-s,-t,?_⟩
    simp only [negproj,s,t]
    omega
  · refine ⟨s,t,?_⟩
    unfold s t
    omega

theorem pair_sep {a b c d : Nat} (h : PairsOK (a,b) (c,d))
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) : Separated a b c d := by
  rcases h with h | h
  · exact xsep h
  · simp only [good, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      hac,had,hbc,hbd,false_or] at h
    rcases h with ((h | h) | h) | h
    · exact ysep h
    · exact (ysep h).symm
    · exact strict_sep h
    · exact (strict_sep h).symm

theorem edges_sep {a b c d : Nat} (he : (a,b) ∈ edges267) (hf : (c,d) ∈ edges267)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) : Separated a b c d := by
  have hne : (a,b) ≠ (c,d) := fun e => hac (congrArg Prod.fst e)
  have h : check sorted.length sorted = true := count_all.symm ▸ check_all
  rcases check_ok hne monotone_all h (sorted_mem he) (sorted_mem hf) with h | h
  · exact pair_sep h hac had hbc hbd
  · exact (pair_sep h hac.symm hbc.symm had.symm hbd.symm).symm

theorem disjoint_edges {a b c d : Nat} (he : adj a b = true) (hf : adj c d = true)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) : Separated a b c d := by
  rcases (adj_iff_edges _ _).mp he with he | he <;>
    rcases (adj_iff_edges _ _).mp hf with hf | hf
  · exact edges_sep he hf hac had hbc hbd
  · exact (edges_sep he hf had hac hbd hbc).swapRight
  · exact (edges_sep he hf hbc hbd hac had).swapLeft
  · exact (edges_sep he hf hbd hbc had hac).swapLeft.swapRight

/-- Three distinct neighbours at each vertex packed in 9-bit fields. -/
def near0 (v : Nat) : Nat := (0x415eef87d3e5eef97b3f9fafb7abd5eaf900001ec0001009caef70b89c8e370b8dc0e873b95bedf6fb8c00027000804000036596cc6733596cd65349a2cf64b2592cd0000194000100972c35aad970b75aadd68bc5dae566b359adc00025a0080400002b53ea0512853ea14f2994aa34ea753aa1010093c02008051a9744a29188b44a2d109047a350e8743a2c040144004020101204e6743b1d4e675391e8f277389c4e27501008e40200804c26b2e978c05f2e97cb86431984b65b2d97c04012e0040201011548e48251248e49231389a4b229148a49008048c01000006a3f188c86833188cc60381b8d45e2f178cc0200180000000008a4361c0f074361d0d088421f0c864321d0080434010000012130281810070281c080c0582406030181c02000200000000096c0604 >>> (9*v)) &&& 511
def near1 (v : Nat) : Nat := (0x419f0fa7e3f1f2fc7cbfdfcfc7b3f5f6fa72be1ee4723b91ecf071391cce671b99c6e974399c0e772b91bee270b85c0027036998ce683419ad066b4da4d0653459ece5cb31961b0dae194c45b2e174ba5bae96ebd5e2e968bb5cae166b65aad568025a2b940a25229142a450a9d4ca44f29546a246a813e9f23a313c98452311c8e45a39169148239108f46a310e8a44a25100244208e8763c1e0ea783a9ecf478391e4ee76309d0e6730d980e46c2f180c4622f988be6532188b86330980b65e2e974b8022e158904a26130924c2493c9c4c23134964a1a9208e47230d08c40190d06c36198d866391c0d860371a8d05e32188c46001180a8381e100803a200e88c44200d0843e1e04870361b0d020341403020140a038280e0d06028080b048200606028140801021700805 >>> (9*v)) &&& 511
def near2 (v : Nat) : Nat := (0x41e0b07834160d007fc0600fd7f3fdfcfb7abedf8f74fb95f6f177bc5e0ef783a9d2eb7539dd0e974395c8e573391c4b472b6db2db6d365b4d469b55a8d16934da4cf64b3da0cb39ae59ec561b1588c3622f97abf5f2ed78bd5e2e570b95d2e16cb35cabd5aaf572b55ca853aa550a55329d4ca34ea8d48a22423546994ba6530974c24922934923d209148235188d47231145c46a0d028341205047c3d9f4f8793d1ecf477389dcf0760e184ee6d359b4d86b36198ca673318cc86532184c06131180bc5b3095caa572b154ac5027944a04d2713c9c4b2292c984a240d496411f904803f200e8723b1d0dc70391c0d468351b0d064041a8ac522b150a454241189448211108c441f0c87c401e0e0243e150985428130a0381a0f0702c180d060241009050200c03049841206 >>> (9*v)) &&& 511
def checkNbr (v : Nat) : Bool :=
  adj v (near0 v) && adj v (near1 v) && adj v (near2 v) &&
  near0 v != near1 v && near0 v != near2 v && near1 v != near2 v

theorem checkNbr_all : (List.range 267).all checkNbr = true := by decide +kernel

theorem spare {v : Nat} (hv : v < 267) (a b : Nat) :
    ∃ w, adj v w = true ∧ w ≠ a ∧ w ≠ b := by
  have h := List.all_eq_true.mp checkNbr_all v (List.mem_range.mpr hv)
  simp only [checkNbr,Bool.and_eq_true,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h01⟩,h02⟩,h12⟩ := h
  by_cases h : near0 v ≠ a ∧ near0 v ≠ b
  · exact ⟨_,h0,h⟩
  by_cases h' : near1 v ≠ a ∧ near1 v ≠ b
  · exact ⟨_,h1,h'⟩
  exact ⟨_,h2,by omega⟩

theorem point_edge {a b v : Nat} (he : adj a b = true) (hv : v < 267)
    (ha : v ≠ a) (hb : v ≠ b) : Separated a b v v := by
  obtain ⟨w,hvw,hw,hw'⟩ := spare hv a b
  obtain ⟨s,t,hac,_,hbc,_⟩ := disjoint_edges he hvw ha.symm hw.symm hb.symm hw'.symm
  exact ⟨s,t,hac,hac,hbc,hbc⟩

theorem vertex_injective {u v : Nat} (hu : u < 267) (hv : v < 267)
    (he : (x u,y u) = (x v,y v)) : u = v := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨w,huw,hw,_⟩ := spare hu v v
  obtain ⟨s,t,hlt,_⟩ := point_edge huw hv (Ne.symm hne) hw.symm
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  simp [proj,hx,hy] at hlt

/-- A rational point (X/D,Y/D) with positive denominator belongs to segment ab
iff there are nonnegative, nonzero-in-total integer weights p,q as below. -/
def AtWeights (a b : Nat) (X Y D p q : Int) : Prop :=
  0 ≤ p ∧ 0 ≤ q ∧ 0 < p+q ∧
  (p+q)*X = D*(p*x a + q*x b) ∧
  (p+q)*Y = D*(p*y a + q*y b)

def OnSegment (a b : Nat) (X Y D : Int) : Prop :=
  0 < D ∧ ∃ p q : Int, AtWeights a b X Y D p q

theorem AtWeights.projection {a b : Nat} {X Y D p q : Int}
    (h : AtWeights a b X Y D p q) (s t : Int) :
    (p+q)*(s*X+t*Y) = D*(p*proj s t a + q*proj s t b) := by
  obtain ⟨_,_,_,hx,hy⟩ := h
  rw [Int.mul_add, Int.mul_left_comm (p+q) s, Int.mul_left_comm (p+q) t, hx, hy]
  unfold proj
  grind

theorem OnSegment.bounds {a b : Nat} {X Y D : Int}
    (h : OnSegment a b X Y D) (s t : Int) :
    D*min (proj s t a) (proj s t b) ≤ s*X+t*Y ∧
    s*X+t*Y ≤ D*max (proj s t a) (proj s t b) := by
  obtain ⟨hd,p,q,w⟩ := h
  have hp := w.projection s t
  obtain ⟨hp0,hq0,hpq,_,_⟩ := w
  constructor
  · apply Int.le_of_mul_le_mul_left _ hpq
    rw [hp, Int.mul_left_comm (p+q) D]
    apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt hd)
    rw [Int.add_mul]
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (Int.min_le_left _ _) hp0)
      (Int.mul_le_mul_of_nonneg_left (Int.min_le_right _ _) hq0)
  · apply Int.le_of_mul_le_mul_left _ hpq
    rw [hp, Int.mul_left_comm (p+q) D]
    apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt hd)
    rw [Int.add_mul]
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (Int.le_max_left _ _) hp0)
      (Int.mul_le_mul_of_nonneg_left (Int.le_max_right _ _) hq0)

theorem Separated.no_intersection {a b c d : Nat} (h : Separated a b c d)
    {X Y D : Int} (he : OnSegment a b X Y D) (hf : OnSegment c d X Y D) : False := by
  obtain ⟨s,t,h1,h2,h3,h4⟩ := h
  have hlt : max (proj s t a) (proj s t b) < min (proj s t c) (proj s t d) := by omega
  have hh := Int.mul_lt_mul_of_pos_left hlt he.1
  have hh1 := (he.bounds s t).2
  have hh2 := (hf.bounds s t).1
  omega

theorem no_vertex {a b v : Nat} (he : adj a b = true) (hv : v < 267)
    (ha : v ≠ a) (hb : v ≠ b) :
    ¬ OnSegment a b (x v) (y v) 1 := by
  have hw : OnSegment v v (x v) (y v) 1 := by
    refine ⟨by decide,1,0,?_⟩
    simp [AtWeights]
  exact fun h => (point_edge he hv ha hb).no_intersection h hw

theorem no_crossing {a b c d : Nat} (he : adj a b = true) (hf : adj c d = true)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    {X Y D : Int} (hab : OnSegment a b X Y D) (hcd : OnSegment c d X Y D) : False :=
  (disjoint_edges he hf hac had hbc hbd).no_intersection hab hcd

private theorem weights_identity (A B C Z D p q r w : Int) (hD : 0 < D)
    (h : (p+q)*Z = D*(p*A + q*B)) (h' : (r+w)*Z = D*(r*A + w*C)) :
    q*(r+w)*(B-A) = w*(p+q)*(C-A) := by
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hD)
  have hc : (r+w)*(D*(p*A+q*B)) = (p+q)*(D*(r*A+w*C)) := by
    rw [← h, ← h', Int.mul_left_comm]
  grind

private theorem compare_weights {a b c : Nat} {X Y D p q r w : Int} (hD : 0 < D)
    (h : AtWeights a b X Y D p q) (h' : AtWeights a c X Y D r w)
    (hpos : 0 < q) (hs : Separated a b c c) :
    w*(p+q) < q*(r+w) := by
  obtain ⟨s,t,hac,_,hbc,_⟩ := hs
  have e := weights_identity _ _ _ _ _ _ _ _ _ hD (h.projection s t) (h'.projection s t)
  have hlt : proj s t b - proj s t a < proj s t c - proj s t a := by omega
  have hc := Int.mul_lt_mul_of_pos_left hlt (Int.mul_pos hpos h'.2.2.1)
  rw [e] at hc
  apply Int.lt_of_not_ge
  intro hge
  have hk := Int.mul_le_mul_of_nonneg_right hge
    (show 0 ≤ proj s t c - proj s t a by omega)
  omega

private theorem endpoint {a b : Nat} {X Y D p : Int} (h : AtWeights a b X Y D p 0) :
    X = D*x a ∧ Y = D*y a := by
  obtain ⟨_,_,hp,hx,hy⟩ := h
  simp only [Int.add_zero,Int.zero_mul] at hp hx hy
  have hp' := Int.ne_of_gt hp
  rw [Int.mul_left_comm D p] at hx hy
  exact ⟨Int.eq_of_mul_eq_mul_left hp' hx, Int.eq_of_mul_eq_mul_left hp' hy⟩

private theorem bounds {a b : Nat} (h : adj a b = true) : a < 267 ∧ b < 267 ∧ a ≠ b := by
  simp only [adj, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2⟩

theorem incident_edges {a b c : Nat} (he : adj a b = true) (hf : adj a c = true)
    (hne : b ≠ c) {X Y D : Int} (hab : OnSegment a b X Y D) (hac : OnSegment a c X Y D) :
    X = D*x a ∧ Y = D*y a := by
  obtain ⟨hd,p,q,h⟩ := hab
  obtain ⟨_,r,w,h'⟩ := hac
  by_cases hq : q = 0
  · subst q
    exact endpoint h
  by_cases hw : w = 0
  · subst w
    exact endpoint h'
  obtain ⟨_,hb,hab⟩ := bounds he
  obtain ⟨_,hc,hac⟩ := bounds hf
  have hq' : 0 < q := by have := h.2.1; omega
  have hw' : 0 < w := by have := h'.2.1; omega
  have h1 := compare_weights hd h h' hq' (point_edge he hc hac.symm hne.symm)
  have h2 := compare_weights hd h' h hw' (point_edge hf hb hab.symm hne)
  exact False.elim (Int.lt_asymm h1 h2)

/-- Drawing conditions for exactly the 267 vertices and Boolean adjacency
from Graph.lean. Both endpoint orders are allowed. -/
structure IntegerDrawing : Prop where
  distinct : ∀ {u v : Nat}, u < 267 → v < 267 → (x u,y u) = (x v,y v) → u = v
  point_separated : ∀ {a b v : Nat}, adj a b = true → v < 267 →
    v ≠ a → v ≠ b → Separated a b v v
  point_off : ∀ {a b v : Nat}, adj a b = true → v < 267 →
    v ≠ a → v ≠ b → ¬ OnSegment a b (x v) (y v) 1
  edges_separated : ∀ {a b c d : Nat}, adj a b = true → adj c d = true →
    a ≠ c → a ≠ d → b ≠ c → b ≠ d → Separated a b c d
  disjoint : ∀ {a b c d : Nat}, adj a b = true → adj c d = true →
    a ≠ c → a ≠ d → b ≠ c → b ≠ d → ∀ {X Y D : Int},
    OnSegment a b X Y D → OnSegment c d X Y D → False
  incident : ∀ {a b c : Nat}, adj a b = true → adj a c = true → b ≠ c →
    ∀ {X Y D : Int}, OnSegment a b X Y D → OnSegment a c X Y D →
    X = D*x a ∧ Y = D*y a

theorem integer_drawing : IntegerDrawing :=
  ⟨@vertex_injective, @point_edge, @no_vertex, @disjoint_edges, @no_crossing, @incident_edges⟩

#print axioms integer_drawing
end Graph.Straight
