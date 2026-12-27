From Huma Require Import HumaDutResultCheck.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaNative HumaDutBus HumaDutPack HumaDutLdOwnerPins HumaDutExLoadAgPins
 HumaDutExLoadArray.
Import ReadZero Bus Pack LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutExLoadBank HumaDutReadBank HumaDutNpcDeepLdIqLsuResult.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuDataGate HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdEligible HumaDutPipelineLoadWordMux
 HumaDutGuard HumaDutLoadCore HumaDutNpcDeepLdKeep HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepLdResponse HumaDutNpcDeepLdMask HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdIqLsuClean HumaDutPipelineLoadChannel HumaDutExLoadQueue
 HumaDutTrace HumaDutWbRobRetained HumaDutExLoadAgIssue HumaDutExLoadLast.
From Huma Require Import HumaDutNpcDeepLdIqS2Record HumaDutInput HumaDutRetire HumaDutMatchDecodeBus
 HumaDutExLoadResponse HumaDutReadRoute HumaDutPipelineLoadDevicePort HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState.
From Huma Require Import HumaDutEdge HumaNative HumaDutSelect. 
Import LoadLogic ExLoadMux NpcDeepLdEval NpcBankCheck Select.
From Huma Require Import HumaDutMatchFtqLogic HumaDutStore.
Import NativeStore MatchFtqBus.
From Huma Require Import HumaDutPtwNextOneHot HumaDutPipelineLoadHeldMmLlcMux HumaDutPipelineLoadHeldMmLlcVector.
Module PipelineLoadHeldMmLlcChoice.
Import PipelineLoadHeldMmLlcMux PipelineLoadHeldMmLlcVector.
Lemma decoded d st (H:observed d st) x:good d st 8 vec x ->
 word st 196934=Z.land x ((-x) mod 2^8).
Proof.
 intros G.
 assert (A:drives (L 196932 67 358) 8 (VExprUniOp VUniNeg (RV.resize 8 vec))) by (vm_compute;reflexivity).
 assert (B:drives (L 196933 102 674) 8 (VExprBinOp VBinAdd (node 196932) (RV.lit 8 1))) by (vm_compute;reflexivity).
 assert (C:drives (L 196934 107 100) 8 (VExprBinOp VBinBAnd vec (node 196933))) by (vm_compute;reflexivity).
 pose proof G as [W V].
 assert (N:rd d st 196932=value 8 (2^8-1-x)).
 { apply (compute _ _ H _ _ _ _ _ _ A). apply Pack.resize_same;[lia|lia|].
   exact (proj2 (MatchFtqBus.invert d st 8 (RV.resize 8 vec) x
      (conj W (Pack.resize_same d st 8 vec x ltac:(lia) W V)))). }
 assert (Y:good d st 8 (node 196933) ((-x) mod 2^8)).
 { assert (R:0<=(-x) mod 2^8<2^8) by (apply Z.mod_pos_bound;lia).
   split;[exact R|]. apply (compute _ _ H _ _ _ _ _ _ B).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in N. rewrite N.
   change (value 8 (Z.land ((((2^8-1-x) mod 2^8+1) mod 2^8) mod 2^8) (Z.ones 8))=value 8 ((-x) mod 2^8)).
   rewrite Z.land_ones,!Z.mod_mod by lia. rewrite (Z.mod_small (2^8-1-x) (2^8)) by lia.
   replace (2^8-1-x+1) with (-x+1*2^8) by lia. rewrite Z.mod_add by lia. reflexivity. }
 exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ C ltac:(lia)
    (clear_bits _ _ 8 ltac:(lia) _ _ _ _ G Y))).
Qed.
Lemma choice d st (H:observed d st) i:(i<8)%nat -> sel st (Z.of_nat i)=true ->
 flag st (268702+16*Z.of_nat i)=true /\ forall j,0<=j<8 -> sel st j=(j=?Z.of_nat i).
Proof.
 intros I U. destruct (vector _ _ H) as [x [B F]].
 unfold sel in *. rewrite (decoded _ _ H _ B),Z.land_spec,Z.mod_pow2_bits_low in U by lia.
 apply andb_prop in U as [A C]. split;[exact (F i I A)|].
 intros j J. rewrite (decoded _ _ H _ B),Z.land_spec,Z.mod_pow2_bits_low by lia.
 destruct (Z.eqb_spec j (Z.of_nat i)) as [->|D];[rewrite A,C;reflexivity|].
 destruct (Z.lt_ge_cases j (Z.of_nat i)).
 - rewrite (PtwOneHot.least _ j (Z.of_nat i) ltac:(lia) A C). reflexivity.
 - destruct (Z.testbit x j) eqn:X;[|reflexivity]. destruct (Z.testbit (-x) j) eqn:Y;[|reflexivity].
   pose proof (PtwOneHot.least _ (Z.of_nat i) j ltac:(lia) X Y). congruence.
Qed.
End PipelineLoadHeldMmLlcChoice.
