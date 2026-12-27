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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecode
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutMatchLatch HumaDutMatchDispatch HumaDutStqWrite.
Import MatchTree MatchExtract MatchPipe LoadLogic.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchReplay.
Import MatchDecodeBus MatchReplay.
From Huma Require Import HumaDutMatchPipeEdge HumaDutStq HumaDutExLoadBits HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBDispatch.
From Huma Require Import HumaDutStqFastTypeQBStage .
From Huma Require Import HumaDutStqFastTypeQBTransfer .
From Huma Require Import HumaDutStqFastTypeQBStageBits .
From Huma Require Import HumaDutStqFastTypeQBEdge HumaDutStqFastTypeQBTrace.
From Huma Require Import HumaDutStqFastTypeQBTime .
From Huma Require Import HumaDutStqFastTypeQBPrefix HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeQBPack .
From Huma Require Import HumaDutStqFastTypeQBNow .
From Huma Require Import HumaDutStqFastTypeQBNowEdge .
From Huma Require Import HumaDutStqFastTypeQBFree HumaDutStqFastTypeQBGrantTree HumaDutStqFastTypeQBGrantPins.
From Huma Require Import HumaDutStqFastTypeQBSlots HumaDutWbRobMask HumaDutRobDoneTally HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutStqFastTypeQBRankPins HumaDutNpcNextCond.
From Huma Require Import HumaDutStqFastTypeQBRank HumaDutStqFastTypeQBFire.
From Huma Require Import HumaDutStqFastTypeQBSelection HumaDutPtwNextOneHot.
Module StqFastTypeQBOne.
Import StqFastTypeQBSlots StqFastTypeQBPrefix StqFastTypeQBSelection MatchFtqBus.
Definition neg i:=nth i [(ReadZero.L 153002 13 1035);(ReadZero.L 153056 115 101);(ReadZero.L 153078 131 60);(ReadZero.L 153099 161 441);(ReadZero.L 153128 193 307);(ReadZero.L 153145 221 687);(ReadZero.L 153162 266 193);(ReadZero.L 153194 270 481)] (ReadZero.L 0 0 0).
Lemma cert l : (l<8)%nat ->
 atwidth (avail l) 32 /\
 drives (neg l) 32 (VExprUniOp VUniNeg (RV.resize 32 (op (avail l)))) /\
 drives (StqFastTypeQBSlots.low l) 32 (VExprBinOp VBinAdd (op (neg l)) (RV.lit 32 1)) /\
 drives (alloc l) 32 (VExprBinOp VBinBAnd (op (avail l)) (op (StqFastTypeQBSlots.low l))).
Proof. intro I. do 8 (destruct l;[vm_compute;repeat split;reflexivity|]);lia. Qed.
Lemma data d st l : observed d st -> (l<8)%nat ->
 let x:=word st (id (avail l)) in
 word st (id (alloc l))=Z.land x ((-x) mod 2^32).
Proof.
 intros H I x. destruct (cert l I) as (F&A&B&C).
 destruct (PhysicalPc.get d st H _ _ _ _ F) as [W V]. fold x in W,V.
 assert (N:rd d st (id (neg l))=value 32 (2^32-1-x)).
 { apply (compute _ _ H _ _ _ _ _ _ A). apply Pack.resize_same;[lia|lia|].
    exact (proj2 (MatchFtqBus.invert d st 32 (RV.resize 32 (node (id (avail l)))) x
     (conj W (Pack.resize_same d st 32 (node (id (avail l))) x ltac:(lia) W V)))). }
 assert (Y:good d st 32 (node (id (StqFastTypeQBSlots.low l))) ((-x) mod 2^32)).
 { assert (R:0<=(-x) mod 2^32<2^32) by (apply Z.mod_pos_bound;lia).
   split;[exact R|]. apply (compute _ _ H _ _ _ _ _ _ B).
   unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in N. rewrite N.
   change (value 32 (Z.land ((((2^32-1-x) mod 2^32+1) mod 2^32) mod 2^32) (Z.ones 32))=value 32 ((-x) mod 2^32)).
   rewrite Z.land_ones,!Z.mod_mod by lia. rewrite (Z.mod_small (2^32-1-x) (2^32)) by lia.
   replace (2^32-1-x+1) with (-x+1*2^32) by lia. rewrite Z.mod_add by lia. reflexivity. }
 exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ C ltac:(lia)
    (clear_bits _ _ 32 ltac:(lia) (node (id (avail l))) _ _ _ (conj W V) Y))).
Qed.
Lemma unique d st l k j : observed d st -> (l<8)%nat -> 0<=k<32 -> 0<=j<32 ->
 selected st l k=true -> selected st l j=true -> k=j.
Proof.
 intros H I K J T U. unfold selected in T,U.
 rewrite (data _ _ _ H I),Z.land_spec,Z.mod_pow2_bits_low,andb_true_iff in T,U by lia.
 destruct T as [A B],U as [C D]. destruct (Z.lt_trichotomy k j) as [X|[X|X]];[|assumption|].
 - pose proof (PtwOneHot.least _ k j ltac:(lia) C D). congruence.
 - pose proof (PtwOneHot.least _ j k ltac:(lia) A B). congruence.
Qed.
Theorem one d st i k j : observed d st -> (i<8)%nat -> 0<=k<32 -> 0<=j<32 ->
 tag st i k=true -> tag st i j=true -> k=j.
Proof.
 intros H I K J T U.
 destruct (assigned H _ _ I K T) as [_ [a [A [V X]]]].
 destruct (assigned H _ _ I J U) as [_ [b [B [W Y]]]].
 assert (E:a=b) by lia. subst b. exact (unique _ _ _ _ _ H A K J X Y).
Qed.
End StqFastTypeQBOne.
