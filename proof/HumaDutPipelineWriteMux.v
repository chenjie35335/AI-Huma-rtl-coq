From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutBus.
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

From Huma Require Import HumaDutArbBus HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuHasData HumaDutExMulCapture.
From Huma Require Import HumaDutPipelineWriteL3 HumaDutPipelineWriteIndex HumaDutNpcDeepLdIqLsuValid
 HumaDutNpcDeepLdEligible.
From Huma Require Import HumaDutPipelineWriteRows HumaDutStqFastTypeQBHeldFeedback.
Module PipelineWriteMux.
Import PipelineWriteRows NpcDeepLdIqLsuValid.
Lemma decode d st rs i : observed d st -> (14<=i<18)%nat ->
 flag st (id (route rs i))=flag st (bank rs (pick st 6 (addr rs i))).
Proof.
 intros H I. destruct (check rs i I) as [A D].
 destruct (good_tap _ _ H 6 _ ltac:(lia) A) as [T F].
 destruct (valid rs) as [V W]. pose proof (ArbBus.evaluate _ _ _ H V) as G. rewrite W in G.
 destruct G as [B E]. set (v:=ArbBus.val st (wires rs)) in *. set (q:=pick st 6 (addr rs i)) in *.
 assert (P:rd d st (id (route rs i))=value 1 (Z.shiftr v q mod 2^1)).
 { apply (compute d st H _ _ _ _ _ _ D).
   unfold ev,gate,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in E,F. rewrite E,F.
   change (Sret (HMapBits (szBAnd (Build_SZ (Z.shiftr (v mod 2^64) (((q mod 2^6)*1) mod 2^32) mod 2^1) 1 false)
    (Build_SZ (2^1-1) 1 false))) = value 1 (Z.shiftr v q mod 2^1)).
   rewrite (Z.mod_small _ _ T),(Z.mod_small _ _ B),Z.mul_1_r,(Z.mod_small q (2^32) ltac:(lia)).
   rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity. }
 unfold flag. rewrite (ExLoadMux.write d st H _ _ _ (width_of _ _ _ D) P).
 pose proof (proj1 (forallb_forall _ _) (fields rs) (Z.to_nat q) ltac:(apply in_seq;lia)) as U.
 cbv beta in U. rewrite Z2Nat.id in U by lia.
 pose proof (ArbBus.slice d st (wires rs) q 1 _ H V ltac:(lia) ltac:(lia) ltac:(lia) (NpcDeepLdEligible.field _ _ _ U)) as X.
 change (bitSlice v q (q+1)=word st (bank rs q)) in X.
 rewrite <-X,bitSlice_alt by lia. unfold bitSlice'. replace (q+1-q) with 1 by lia. now rewrite Z.shiftr_div_pow2 by lia.
Qed.
Theorem selected d st i:observed d st -> (14<=i<18)%nat ->
 flag st (NpcDeepLdIqLsuHasData.selected i)=true ->
 flag st (bank false (word st (PipelineWriteIndex.index i)))=true.
Proof.
 intros H I F. destruct (checked i I) as [(A&_&_&_&J&G&_) B]. rewrite <-B in F.
 pose proof (proj2 (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ J (width_of _ _ _ G) A F)) as P.
 pose proof (decode d st false i H I) as D. unfold route,addr in D. cbn [ExMulCapture.direct pick offset key] in D.
 rewrite P in D.
 assert (X:id (snd (fst (PipelineWriteIndex.route i)))=PipelineWriteIndex.index i).
 { assert (A0:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia. destruct A0 as [->|[->|[->| ->]]];reflexivity. }
 rewrite <-X. symmetry. exact D.
Qed.
Theorem response d st i:observed d st -> (14<=i<18)%nat ->
 flag st (PipelineWriteL3.rsok i)=true ->
 flag st (bank true (PipelineWriteIndex.response st i))=true.
Proof. intros H I F. exact (eq_trans (eq_sym (decode _ _ true i H I)) F). Qed.
End PipelineWriteMux.
