From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero Pack Select.

From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutGprPermitTree.

From Huma Require Import HumaDutGprPermitPins.
Import GprPermitTree GprPermitFast.
From Huma Require Import HumaDutStqFastTypeQBDFloat HumaDutGprPositivePins HumaDutStqFastTypeQBDFlow.
From Huma Require Import HumaDutStqFastTypeQBDFloatPins HumaDutGprPositiveOp
 HumaDutGprPositiveFields HumaDutGprPositivePins HumaDutGprPositiveBit HumaDutStqFastTypeQBDFlow.
Module StqFastTypeQBDFields.

Import GprPositivePins GprPositiveOp GprPositiveFields StqFastTypeQBDFloatPins StqFastTypeQBDFlow.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma address l a b z : drives l 6 (band a (mask6 (op b))) ->
 good d st 6 a z -> PhysicalGuard.read d st (id b) true ->
 word st (id l)=z.
Proof.
 intros D [V A] R. apply (MatchFtqBus.same d st _ 6 _). split;[exact V|].
 apply (compute _ _ H _ _ _ _ _ _ D).
 apply Pack.resize_same;[lia|exact V|].
 unfold ev,band,op,node,mask6,join,RV.cast. cbn [evalExpr sfbits].
 unfold ev in A. unfold PhysicalGuard.read in R. rewrite A,R.
 change (value 6 (Z.land (z mod 2^6 mod 2^6) (Z.ones 6))=value 6 z).
 rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ V) by lia. reflexivity.
Qed.
Lemma fields i : (i<8)%nat ->
 let x:=GprPermitPins.port i in let q:=queue x in fault st q=0 ->
 word st (id (source_addr i))=pick st 5 (t q 43 31) /\ word st (id (source_fp i))=0.
Proof.
 intros I x q F. destruct (StqFastTypeQBDFloatPins.each _ I) as [EQ [D SP]].
 pose proof (proj1 (GprPermitPins.each i I)) as Q.
 pose proof (proj2 (GprPositivePins.wires i I)) as A. unfold field in A. cbv zeta in A.
 rewrite !andb_true_iff in A.
 destruct A as [[[[[[[[[[[[V _] _] _] _] _] _] _] _] _] _] _] _].
 pose proof (proj2 (piece_value _ _ H _ Q 10 1 ltac:(lia) ltac:(lia) ltac:(lia))) as L.
 change (ev d st (piece q 10 1)=value 1 (fault st q)) in L. rewrite F in L.
 pose proof (inv _ _ H _ _ false V L) as VAL.
 split.
 - destruct (piece_value _ _ H _ Q 31 5 ltac:(lia) ltac:(lia) ltac:(lia)) as [B P].
   pose proof (join_value d st 1 5 (RV.lit 1 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl P) as R.
   unfold parts in R. rewrite Zmod_0_l,Z.shiftl_0_l,Z.lor_0_l,(Z.mod_small _ _ B) in R by lia.
   refine (address _ _ _ _ D _ VAL). split;[unfold q,x;lia|exact R].
 - pose proof (certified _ I) as K.
   destruct (StqFastTypeQBDFloat.vector d st H _ _ K) as (z&G&Z).
   rewrite <- (MatchFtqBus.same _ _ _ _ _ G) in Z.
   assert (W:atwidth (root (tree i)) 7).
   { revert K. generalize (tree i). intros v. destruct v;cbn [root StqFastTypeQBDFloat.certify];intro K;
     [|apply andb_true_iff in K as [_ K]|apply andb_true_iff in K as [_ K]];
     exact (width_of _ _ _ (StqFastTypeQBDFloat.extract _ _ _ _ K)). }
   pose proof (GprPositiveBit.tap d st H _ _ 4 _ W ltac:(lia) ltac:(lia) Z) as ZERO.
   pose proof (TrapLogic.band _ _ H _ _ _ _ _ false true SP ZERO VAL) as NO.
   unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ NO)). reflexivity.
Qed.
End Circuit.
End StqFastTypeQBDFields.
