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
Definition tree4 := Mux
  (Arm (pin 55707 193 206 32) (plain (L 325390 118 364) 1) (L 56005 195 255) (L 56005 195 255))
  (Arm (Cat (Lit 31 0) (pin 56004 161 329 1)) (plain (L 56034 161 334) 1) (L 56006 162 265) (L 56007 196 694))
  (Arm (pin 55731 197 329 32) (plain (L 56033 162 264) 1) (L 56008 217 32) (L 56009 218 264))
  [(Arm (pin 55996 163 371 32) (ReadZero.t (L 325391 160 226) 36 25) (L 56010 190 0) (L 56011 222 247)); (Arm (Cat (Cat (Cat (Cat (Cat (pin 55800 196 726 1) (pin 55799 196 725 1)) (Cat (pin 55798 196 724 1) (pin 55797 196 723 1))) (Cat (Cat (pin 55796 196 722 1) (pin 55795 196 721 1)) (Cat (pin 55794 196 720 1) (pin 55793 196 719 1)))) (Cat (Cat (Cat (pin 55792 196 718 1) (pin 55791 196 717 1)) (Cat (pin 55790 196 716 1) (pin 55789 196 715 1))) (Cat (Cat (pin 55788 196 714 1) (pin 55787 196 713 1)) (Cat (pin 55786 196 712 1) (pin 55785 196 711 1))))) (Cat (Cat (Cat (Cat (pin 55784 196 710 1) (pin 55783 196 709 1)) (Cat (pin 55782 196 708 1) (pin 55781 196 707 1))) (Cat (Cat (pin 55780 196 706 1) (pin 55778 196 705 1)) (Cat (pin 55777 196 704 1) (pin 55776 196 703 1)))) (Cat (Cat (Cat (pin 55775 196 702 1) (pin 55774 196 701 1)) (Cat (pin 55773 196 700 1) (pin 55772 196 699 1))) (Cat (Cat (pin 55771 196 698 1) (pin 55770 196 697 1)) (Cat (pin 55769 196 696 1) (pin 55768 196 695 1)))))) (ReadZero.t (L 325391 160 226) 36 22) (L 56012 198 0) (L 56013 247 138)); (Arm (Cat (Lit 31 0) (pin 55768 196 695 1)) (ReadZero.t (L 325391 160 226) 36 18) (L 56014 197 333) (L 56015 250 215)); (Arm (pin 55997 161 328 32) (plain (L 56031 161 332) 1) (L 56016 162 263) (L 56017 251 65)); (Arm (pin 55995 358 56 32) (plain (L 56030 193 204) 1) (L 56018 359 80) (L 56019 360 78)); (Arm (pin 56003 270 414 32) (plain (L 56024 162 261) 1) (L 56020 277 84) (L 56021 360 445))]
  (L 56021 360 445) (L 325391 160 226) (L 56035 365 105).
Lemma wired4 : wired tree4.
Proof. vm_compute; repeat constructor; discriminate. Qed.
