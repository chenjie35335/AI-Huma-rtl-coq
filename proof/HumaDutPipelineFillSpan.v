From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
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

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutWbRobRetained.
Import WbRobRetained.
From Huma Require Import HumaDutPipelineRetryCause.

From Huma Require Import HumaDutPipelineFillPins.
Import PipelineFillPins.
From Huma Require Import HumaDutPipelineFillView.
Import PipelineFillView.

From Huma Require Import HumaDutPipelineFillStage.

From Huma Require Import HumaDutPipelineFillHistory HumaDutPipelineFillQueue HumaDutPipelineFill.
Module PipelineFillSpan.
Definition stalled_at st:=flag st 177697=true /\ flag st 185245=false /\
 PipelineFillQueue.cnt st=8 /\ PipelineFillQueue.response st=false /\ flag st 185242=true.
Lemma pair init env s j:DutTrace.legal init env s (S j) -> MatchDecodeBus.powered (env j)=true ->
 held (fst(s j)) -> held (fst(s(S j))) ->
 word (fst(s(S j))) 185709=word (fst(s j)) 185709 /\ stalled_at (fst(s(S j))).
Proof.
 intros L P X Y. destruct (PipelineFillStage.step _ _ _ _ L) as [A B].
 pose proof (proj2 A (conj P X)) as V.
 destruct (proj2 (PipelineFillHistory.invariant _ _ _ _ L ltac:(lia)) V) as [R _].
 split;[rewrite <-(proj2 R);exact (B X)|].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (stalled _ _ H Y R)) as G.
 assert (U:flag (fst(s(S j))) 177697=true).
 { destruct incoming as (_&_&_&_&_&T&_&_&N&D&_). destruct status as (_&_&_&_&_&_&O).
   pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D (tap_bit _ _ H _ _ _ (width_of _ _ _ T))
     (PipelineRetryCause.invert _ _ H _ _ _ N (tap_bit _ _ H _ _ _ (width_of _ _ _ O))))) as E.
   change (flag (fst(s(S j))) 177697=flag (fst(s(S j))) 177695 && negb (flag (fst(s(S j))) 185245)) in E.
   rewrite E,(PipelineFillHistory.aligned _ _ _ _ L ltac:(lia)),V,G. reflexivity. }
 destruct (PipelineFill.holds _ _ _ _ L ltac:(lia) U) as (C&W&Z0&_).
 exact (conj U (conj G (conj C (conj W Z0)))).
Qed.
Theorem release init env s j:DutTrace.legal init env s (S j) -> MatchDecodeBus.powered (env j)=true ->
 held (fst(s j)) -> PipelineFillQueue.response (fst(s(S j)))=true ->
 flag (fst(s(S j))) 185245=true /\ ~held (fst(s(S j))).
Proof.
 intros L P X R. pose proof (proj2 (proj1 (PipelineFillStage.step _ _ _ _ L)) (conj P X)) as V.
 rewrite <-(PipelineFillHistory.aligned _ _ _ _ L ltac:(lia)) in V.
 destruct (PipelineFill.released _ _ _ _ L ltac:(lia) V R) as [A B]. split;[exact A|].
 intros [_ E]. rewrite B in E. discriminate E.
Qed.
Definition run (env:nat->State) (s:nat->IFF) k j:=
 (forall t,(k<=t<=j)%nat -> held (fst(s t))) /\
 (forall t,(k<=t<j)%nat -> MatchDecodeBus.powered (env t)=true).
Theorem continuous init env s j k:DutTrace.legal init env s j -> run env s k j ->
 forall t,(k<t<=j)%nat ->
 word (fst(s t)) 185709=word (fst(s k)) 185709 /\ stalled_at (fst(s t)).
Proof.
 intros L [H R] t. induction t as [|t IH];[lia|]. intro I.
 destruct (pair _ _ _ t (prefix _ _ _ _ (S t) L ltac:(lia))
   (R t ltac:(lia)) (H t ltac:(lia)) (H (S t) ltac:(lia))) as [E A].
 split;[rewrite E|exact A]. destruct (Nat.eq_dec t k) as [->|Z0];[reflexivity|exact (proj1 (IH ltac:(lia)))].
Qed.
Corollary seven init env s k:DutTrace.legal init env s (k+6)%nat -> run env s k (k+6)%nat ->
 forall n,(1<=n<=6)%nat -> word (fst(s(k+n)%nat)) 185709=word (fst(s k)) 185709 /\ stalled_at (fst(s(k+n)%nat)).
Proof. intros L R n I. exact (continuous _ _ _ _ _ L R (k+n)%nat ltac:(lia)). Qed.
End PipelineFillSpan.
