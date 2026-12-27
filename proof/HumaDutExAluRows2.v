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
Definition tree2 := Mux
  (Arm (pin 54723 193 190 32) (plain (L 326306 118 352) 1) (L 55028 195 219) (L 55028 195 219))
  (Arm (Cat (Lit 31 0) (pin 55027 161 301 1)) (plain (L 55058 161 306) 1) (L 55029 162 243) (L 55030 196 616))
  (Arm (pin 54747 197 315 32) (plain (L 55057 162 242) 1) (L 55031 217 22) (L 55032 218 254))
  [(Arm (pin 55020 163 359 32) (ReadZero.t (L 326307 160 222) 36 25) (L 55034 189 158) (L 55035 222 237)); (Arm (Cat (Cat (Cat (Cat (Cat (pin 54818 196 648 1) (pin 54817 196 647 1)) (Cat (pin 54816 196 646 1) (pin 54815 196 645 1))) (Cat (Cat (pin 54814 196 644 1) (pin 54812 196 643 1)) (Cat (pin 54811 196 642 1) (pin 54810 196 641 1)))) (Cat (Cat (Cat (pin 54809 196 640 1) (pin 54808 196 639 1)) (Cat (pin 54807 196 638 1) (pin 54806 196 637 1))) (Cat (Cat (pin 54805 196 636 1) (pin 54804 196 635 1)) (Cat (pin 54803 196 634 1) (pin 54802 196 633 1))))) (Cat (Cat (Cat (Cat (pin 54801 196 632 1) (pin 54800 196 631 1)) (Cat (pin 54799 196 630 1) (pin 54798 196 629 1))) (Cat (Cat (pin 54797 196 628 1) (pin 54796 196 627 1)) (Cat (pin 54795 196 626 1) (pin 54794 196 625 1)))) (Cat (Cat (Cat (pin 54793 196 624 1) (pin 54791 196 623 1)) (Cat (pin 54790 196 622 1) (pin 54789 196 621 1))) (Cat (Cat (pin 54788 196 620 1) (pin 54787 196 619 1)) (Cat (pin 54786 196 618 1) (pin 54785 196 617 1)))))) (ReadZero.t (L 326307 160 222) 36 22) (L 55036 197 320) (L 55037 247 128)); (Arm (Cat (Lit 31 0) (pin 54785 196 617 1)) (ReadZero.t (L 326307 160 222) 36 18) (L 55038 197 319) (L 55039 250 205)); (Arm (pin 55021 161 300 32) (plain (L 55055 161 304) 1) (L 55040 162 241) (L 55041 251 55)); (Arm (pin 55018 358 54 32) (plain (L 55054 193 188) 1) (L 55042 359 78) (L 55043 360 76)); (Arm (pin 55026 270 406 32) (plain (L 55047 162 239) 1) (L 55044 277 76) (L 55045 360 443))]
  (L 55045 360 443) (L 326307 160 222) (L 55059 365 103).
Lemma wired2 : wired tree2.
Proof. vm_compute; repeat constructor; discriminate. Qed.
