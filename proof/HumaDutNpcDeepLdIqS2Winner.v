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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import ReadZero LoadLogic.

From Huma Require Import HumaDutExLoadResponse.

From Huma Require Import HumaDutStqFastTypeQBHeldFeedback.

From Huma Require Import HumaDutPipelineWritePort.
Import PipelineWritePort.

From Huma Require Import HumaDutTrace HumaDutMatchDecodeBus HumaDutPipelineWriteDcl
 HumaDutPipelineWriteFeedback.
Import HumaNative.

From Huma Require Import HumaDutPipelineWriteBits HumaDutPipelineWriteValid
 HumaDutPipelineRetryPins HumaDutPipelineRetryEntry HumaDutPipelineRetryCompare
 HumaDutPipelineRetryGrant HumaDutNpcDeepLdIqS2Clean.
Module NpcDeepLdIqS2Winner.
Import PipelineWriteBits PipelineWriteValid PipelineRetryPins PipelineRetryEntry
 PipelineWriteFeedback StqFastTypeQBHeldFeedback.
Definition winner st i:=flag st (id (request (wires i)))=true /\ flag st (id (grant (lane i)))=true.
Theorem source init env s j i q:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 PipelineWriteDcl.returned (fst(s(S j))) q i ->
 (0<j)%nat /\ MatchDecodeBus.powered (env j)=true /\ winner (fst(s j)) i.
Proof.
 intros L I W.
 destruct (NpcDeepLdIqS2Clean.clean _ _ _ _ _ _ L I W) as (B&R&_).
 destruct (PipelineWritePort.previous _ _ _ _ _ _ L I W) as [_ A].
 destruct PipelineWriteValid.layout as (_&_&_&_&_&_&M&N&C&_).
 destruct (clocked _ _ _ _ i _ _ (ReadZero.L 178569 818 722) L I C N (width_of _ _ _ M) B) as [J [V _]].
 destruct (PipelineWriteValid.active _ _ _ _ _ _ _ L I (proj1 (PipelineWriteFeedback.verify _ I)) B A) as [_ K].
 exact (conj J (conj V (conj K (PipelineRetryGrant.returned _ _ _ _ _ L I K V R)))).
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma clear i n m:(14<=i<18)%nat -> (n<=m<6)%nat ->
 flag st (id (sel (at_ i m)))=true -> flag st (id (block (at_ i n)))=false.
Proof.
 intro I. induction m as [|m IH];intros U T.
 - assert (n=0%nat) as -> by lia.
   destruct (PipelineRetryCompare.mux i 0 I ltac:(lia)) as [D V].
   unfold flag in T. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 1 ltac:(lia) D
     (tap_bit _ _ H _ _ _ V) ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])) in T.
   destruct (flag st (id (block (at_ i 0)))) eqn:F;[discriminate|reflexivity].
 - destruct (PipelineRetryCompare.mux i (S m) I ltac:(lia)) as [D V].
   unfold flag in T. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) D
     (tap_bit _ _ H _ _ _ V) ltac:(split;[lia|reflexivity])
     (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (proj1 (PipelineRetryCompare.mux i m I ltac:(lia)))))) in T.
   destruct (flag st (id (block (at_ i (S m))))) eqn:F;[discriminate|]. destruct (Nat.eq_dec n (S m)) as [->|E];[exact F|exact (IH ltac:(lia) T)].
Qed.
Lemma pass i n:(14<=i<18)%nat -> (n<6)%nat -> winner st i -> flag st (id (block (at_ i n)))=false.
Proof.
 intros I N [_ K]. destruct (verified _ I) as (_&_&_&_&_&_&_&_&_&_&_&T&U&_).
 apply (clear i n 5 I ltac:(lia)).
 exact (proj2 (high _ _ H _ _ _ U (width_of _ _ _ T) (width_of _ _ _ (proj1 (PipelineRetryCompare.mux i 5 I ltac:(lia)))) K)).
Qed.
End Run.
End NpcDeepLdIqS2Winner.
