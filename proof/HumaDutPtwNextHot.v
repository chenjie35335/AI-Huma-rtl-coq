From Coq Require Import btauto.Btauto.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutPtwNextThreshold HumaDutPtwNextAddress HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextSelect.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutPtwNextPacked HumaDutPtwNextSelectCheck
  HumaDutWalkNextBarePhase HumaDutWalkNextBareIdle HumaDutPtwNextLookupRecords.
From Huma Require Import HumaDutPtwNextPpn HumaDutPtwNextResult HumaDutPtwNextPayload
  HumaDutPtwNextAligned HumaDutPtwNextObserved HumaDutPtwNextKeep HumaDutPtwNextValid
  HumaDutPtwNextPage HumaDutPtwNextDirect.
From Huma Require HumaWalkChecker.
From Huma Require Import HumaDutCsrIrq HumaDutPtwNextTranslated.
From Huma Require Import HumaDutPtwNextGate HumaDutPtwNextHit HumaDutPtwNextAccess HumaDutPtwNextPhysical.
From Huma Require HumaWalkChecker HumaPtw HumaPtwAccess.
From Huma Require Import HumaDutPtwNextRefFault.
Module PtwHot.
Import ArbBus MatchFtqBus.
Definition hits:=
  (Cat (Cat (Cat (Cat (Cat (Cat (Wire 1 (Tap 159856 1 None 129 975))
    (Wire 1 (Tap 159848 1 None 129 974)))
    (Cat (Wire 1 (Tap 159840 1 None 129 973))
    (Wire 1 (Tap 159832 1 None 129 972))))
    (Cat (Cat (Wire 1 (Tap 159824 1 None 129 971))
    (Wire 1 (Tap 159816 1 None 129 970)))
    (Cat (Wire 1 (Tap 159808 1 None 129 969))
    (Wire 1 (Tap 159800 1 None 129 968)))))
    (Cat (Cat (Cat (Wire 1 (Tap 159792 1 None 129 967))
    (Wire 1 (Tap 159784 1 None 129 966)))
    (Cat (Wire 1 (Tap 159776 1 None 129 965))
    (Wire 1 (Tap 159768 1 None 129 964))))
    (Cat (Cat (Wire 1 (Tap 159760 1 None 129 963))
    (Wire 1 (Tap 159753 1 None 129 962)))
    (Cat (Wire 1 (Tap 159745 1 None 129 961))
    (Wire 1 (Tap 159738 1 None 129 960))))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 159731 1 None 129 959))
    (Wire 1 (Tap 159724 1 None 129 958)))
    (Cat (Wire 1 (Tap 159717 1 None 129 957))
    (Wire 1 (Tap 159710 1 None 129 956))))
    (Cat (Cat (Wire 1 (Tap 159703 1 None 129 955))
    (Wire 1 (Tap 159696 1 None 129 954)))
    (Cat (Wire 1 (Tap 159689 1 None 129 953))
    (Wire 1 (Tap 159682 1 None 129 952)))))
    (Cat (Cat (Cat (Wire 1 (Tap 159675 1 None 129 951))
    (Wire 1 (Tap 159668 1 None 129 950)))
    (Cat (Wire 1 (Tap 159661 1 None 129 949))
    (Wire 1 (Tap 159654 1 None 129 948))))
    (Cat (Cat (Wire 1 (Tap 159646 1 None 129 947))
    (Wire 1 (Tap 159638 1 None 129 946)))
    (Cat (Wire 1 (Tap 159630 1 None 129 945))
    (Wire 1 (Tap 159623 1 None 129 944)))))))
    (Cat (Cat (Cat (Cat (Cat (Wire 1 (Tap 159616 1 None 129 943))
    (Wire 1 (Tap 159608 1 None 129 942)))
    (Cat (Wire 1 (Tap 159601 1 None 129 941))
    (Wire 1 (Tap 159594 1 None 129 940))))
    (Cat (Cat (Wire 1 (Tap 159587 1 None 129 939))
    (Wire 1 (Tap 159580 1 None 129 938)))
    (Cat (Wire 1 (Tap 159572 1 None 129 937))
    (Wire 1 (Tap 159564 1 None 129 936)))))
    (Cat (Cat (Cat (Wire 1 (Tap 159556 1 None 129 935))
    (Wire 1 (Tap 159548 1 None 129 934)))
    (Cat (Wire 1 (Tap 159540 1 None 129 933))
    (Wire 1 (Tap 159532 1 None 129 932))))
    (Cat (Cat (Wire 1 (Tap 159524 1 None 129 931))
    (Wire 1 (Tap 159516 1 None 129 930)))
    (Cat (Wire 1 (Tap 159508 1 None 129 929))
    (Wire 1 (Tap 159500 1 None 129 928))))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 159491 1 None 129 927))
    (Wire 1 (Tap 159483 1 None 129 926)))
    (Cat (Wire 1 (Tap 159475 1 None 129 925))
    (Wire 1 (Tap 159467 1 None 129 924))))
    (Cat (Cat (Wire 1 (Tap 159460 1 None 129 923))
    (Wire 1 (Tap 159452 1 None 129 922)))
    (Cat (Wire 1 (Tap 159445 1 None 129 921))
    (Wire 1 (Tap 159438 1 None 129 920)))))
    (Cat (Cat (Cat (Wire 1 (Tap 159431 1 None 129 919))
    (Wire 1 (Tap 159424 1 None 129 918)))
    (Cat (Wire 1 (Tap 159416 1 None 129 917))
    (Wire 1 (Tap 159409 1 None 129 916))))
    (Cat (Cat (Wire 1 (Tap 159402 1 None 129 915))
    (Wire 1 (Tap 159395 1 None 129 914)))
    (Cat (Wire 1 (Tap 159388 1 None 129 913))
    (Wire 1 (Tap 159381 1 None 129 912)))))))).
Lemma layout : ArbBus.valid hits /\ ArbBus.width hits=64.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma cert :
  row_at cells 131 216 = Some (assignment 159857 64 (VExprUniOp VUniNeg (RV.resize 64 (ArbBus.expr hits)))) /\
  row_at cells 133 629 = Some (assignment 159858 64 (VExprBinOp VBinAdd (node 159857) (RV.lit 64 1))) /\
  row_at cells 156 360 = Some (assignment 159859 64 (VExprBinOp VBinBAnd (ArbBus.expr hits) (node 159858))) /\
  row_at cells 132 0 = Some (assignment 159860 1 (VExprUniOp VUniOr (ArbBus.expr hits))).
Proof. vm_compute;repeat split. Qed.
Local Opaque hits.
Lemma circuit d st : observed d st -> let x:=val st hits in
  word st 159859=Z.land x ((-x) mod 2^64) /\ flag st 159860=negb (x=?0).
Proof.
  intros H x. destruct cert as (A & B & C & D).
  pose proof (ArbBus.evaluate _ _ _ H (proj1 layout)) as G. rewrite (proj2 layout) in G. fold x in G.
  split;[|exact (ReadRoute.bit_value _ _ _ _ (PtwRefFault.reduce _ _ H _ _ _ _ _ _ D G))].
  destruct G as [W V].
  assert (N:rd d st 159857=value 64 (2^64-1-x)).
  { apply (compute _ _ H _ _ _ _ _ _ A). apply Pack.resize_same;[lia|lia|].
    exact (proj2 (MatchFtqBus.invert d st 64 (RV.resize 64 (ArbBus.expr hits)) x (conj W (Pack.resize_same d st 64 (ArbBus.expr hits) x ltac:(lia) W V)))). }
  assert (Y:good d st 64 (node 159858) ((-x) mod 2^64)).
  { assert (R:0<=(-x) mod 2^64<2^64) by (apply Z.mod_pos_bound;lia).
    split;[exact R|]. apply (compute _ _ H _ _ _ _ _ _ B).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in N. rewrite N.
    change (value 64 (Z.land ((((2^64-1-x) mod 2^64+1) mod 2^64) mod 2^64) (Z.ones 64))=value 64 ((-x) mod 2^64)).
    rewrite Z.land_ones,!Z.mod_mod by lia. rewrite (Z.mod_small (2^64-1-x) (2^64)) by lia.
    replace (2^64-1-x+1) with (-x+1*2^64) by lia. rewrite Z.mod_add by lia. reflexivity. }
  exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ C ltac:(lia)
    (clear_bits _ _ 64 ltac:(lia) _ _ _ _ (conj W V) Y))).
Qed.
End PtwHot.
