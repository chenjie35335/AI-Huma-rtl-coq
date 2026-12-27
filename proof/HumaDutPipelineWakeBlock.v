From Huma Require Import HumaDutStqFastTypeQBHeldBack.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStatusBits.
From Huma Require Import HumaDutExAluEnable.

From Huma Require Import HumaDutStqFastTypeQBHeldClass.

From Huma Require Import HumaDutStqFastTypeQBHeldStage.
From Huma Require Import HumaDutPipelineWakeInput HumaDutStqFastTypeQBHeldDecode HumaDutPack.
Module PipelineWakeBlock.
Import StatusBits ExAluEnable StqFastTypeQBHeldDecode StqFastTypeQBHeldClass StqFastTypeQBHeldStage
 StqFastTypeQBHeldBack.Ops PipelineWakeInput.
Lemma number x : 0<=x<32 -> lane_bit 32768 x=1 -> x=15.
Proof.
 intro B. assert (N:(Z.to_nat x<32)%nat) by lia. rewrite <- (Z2Nat.id x ltac:(lia)).
 generalize (Z.to_nat x) N. clear N. intros n Q.
 do 32 (destruct n as [|n];[vm_compute;intros;first [discriminate|reflexivity]|]). lia.
Qed.
Lemma fired d st p : observed d st -> setup p -> drives (type_ok p) 1 (PipelineWakeInput.check p) -> flag st (id (fire p))=true ->
 flag st (id (issue p))=true /\ 0<=which st p<32 /\ lane_bit 32768 (which st p)=1.
Proof.
 intros H (T & I & _ & _ & _ & _ & _ & B & _) A F.
 pose proof (good_tap _ _ H 5 _ ltac:(lia) T) as V.
 assert (Q:rd d st (id (type_ok p))=value 1 (lane_bit 32768 (which st p))).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ A).
   exact (shift _ _ (RV.lit 32 32768) _ 32768 _ ltac:(split;[lia|reflexivity]) V). }
 destruct (bool1 (lane_bit 32768 (which st p)) ltac:(apply Z.mod_pos_bound;lia)) as [b E].
 rewrite E in Q. pose proof (logical _ _ H _ _ _ _ b B (tap_bit _ _ H _ _ _ I) Q) as Z.
 rewrite (ReadRoute.bit_value _ _ _ _ Z),andb_true_iff in F. destruct F as [P ->].
 exact (conj P (conj (proj1 V) E)).
Qed.
Lemma available d st m p l w a n : observed d st -> wired p -> choices p l ->
 drives w 17 (VExprBinOp VBinBAnd (op m) (vector l)) ->
 drives a 1 (VExprUniOp VUniOr (op w)) ->
 Select.good d st 17 (op m) n -> (n=0 \/ n=81794) ->
 which st p=15 -> flag st (id a)=false.
Proof.
 intros H P C W A [N V] U F.
 assert (K:Z.land n (hot (which st p))=0) by (rewrite F;destruct U as [->| ->];reflexivity).
 assert (T:0<=hot (which st p)<2^17) by (apply (StatusBits.bound _ _ 1 16);lia).
 pose proof (hot_ok _ _ _ _ H P C) as Q.
 assert (Z:rd d st (id w)=value 17 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ W).
   apply Pack.resize_same;[lia|lia|].
   unfold ev. cbn [evalExpr]. fold (ev d st). rewrite V,Q.
   change (value 17 (Z.land ((n mod 2^17) mod 2^17) ((hot (which st p) mod 2^17) mod 2^17))=value 17 0).
   rewrite !Z.mod_mod,(Z.mod_small _ _ N),(Z.mod_small _ _ T),K by lia. reflexivity. }
 apply (ReadRoute.bit_value d st _ false).
 apply (Frame.compute _ _ H _ _ _ _ _ _ A).
 unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in Z. rewrite Z. reflexivity.
Qed.
End PipelineWakeBlock.
