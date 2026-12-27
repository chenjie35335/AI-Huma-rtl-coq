From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExMulMask HumaDutExMulWinner HumaDutArbGate HumaDutArbMerge.
From Huma Require Import HumaDutExAluTree.
Import ExMulMask ExAluTree.
Definition tree5 := Mux
  (Arm (pin 56196 193 214 32) (plain (L 325057 118 370) 1) (L 56495 195 273) (L 56495 195 273))
  (Arm (Cat (Lit 31 0) (pin 56494 161 343 1)) (plain (L 56525 161 348) 1) (L 56497 162 276) (L 56498 196 733))
  (Arm (pin 56220 198 2 32) (plain (L 56524 162 275) 1) (L 56499 217 37) (L 56500 218 269))
  [(Arm (pin 56487 163 377 32) (ReadZero.t (L 325058 160 228) 36 25) (L 56501 190 7) (L 56502 222 252)); (Arm (Cat (Cat (Cat (Cat (Cat (pin 56289 196 765 1) (pin 56288 196 764 1)) (Cat (pin 56287 196 763 1) (pin 56286 196 762 1))) (Cat (Cat (pin 56285 196 761 1) (pin 56284 196 760 1)) (Cat (pin 56283 196 759 1) (pin 56282 196 758 1)))) (Cat (Cat (Cat (pin 56281 196 757 1) (pin 56280 196 756 1)) (Cat (pin 56279 196 755 1) (pin 56278 196 754 1))) (Cat (Cat (pin 56277 196 753 1) (pin 56276 196 752 1)) (Cat (pin 56275 196 751 1) (pin 56274 196 750 1))))) (Cat (Cat (Cat (Cat (pin 56273 196 749 1) (pin 56272 196 748 1)) (Cat (pin 56271 196 747 1) (pin 56270 196 746 1))) (Cat (Cat (pin 56269 196 745 1) (pin 56268 196 744 1)) (Cat (pin 56267 196 743 1) (pin 56266 196 742 1)))) (Cat (Cat (Cat (pin 56265 196 741 1) (pin 56264 196 740 1)) (Cat (pin 56263 196 739 1) (pin 56262 196 738 1))) (Cat (Cat (pin 56261 196 737 1) (pin 56259 196 736 1)) (Cat (pin 56258 196 735 1) (pin 56257 196 734 1)))))) (ReadZero.t (L 325058 160 228) 36 22) (L 56503 198 7) (L 56504 247 143)); (Arm (Cat (Lit 31 0) (pin 56257 196 734 1)) (ReadZero.t (L 325058 160 228) 36 18) (L 56505 198 6) (L 56506 250 220)); (Arm (pin 56488 161 342 32) (plain (L 56522 161 346) 1) (L 56507 162 274) (L 56508 251 70)); (Arm (pin 56485 358 57 32) (plain (L 56521 193 212) 1) (L 56509 359 81) (L 56510 360 79)); (Arm (pin 56493 270 418 32) (plain (L 56514 162 272) 1) (L 56511 277 88) (L 56512 360 446))]
  (L 56512 360 446) (L 325058 160 228) (L 56526 365 106).
Lemma wired5 : wired tree5.
Proof. vm_compute; repeat constructor; discriminate. Qed.
