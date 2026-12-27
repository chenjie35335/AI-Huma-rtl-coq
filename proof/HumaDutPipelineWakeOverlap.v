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
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus LoadLogic.
From Huma Require Import HumaDutPrfEdge.
Import PrfEdge.

From Huma Require Import HumaDutExDiv.
From Huma Require Import HumaDutCsrPathRowIssue HumaDutWbRobRetained.

From Huma Require Import HumaDutWbRobCommit.

From Huma Require Import HumaDutPipelineWakeDivIssue HumaDutExDivSign.
From Huma Require Import HumaDutPipelineWakeInput HumaDutNpcDeepLdIqDivMask HumaDutNpcDeepLdIqDeny
 HumaDutNpcDeepLifeWait HumaDutPipelineWakeBits.
From Huma Require Import HumaDutMatchDecodeBus.
From Huma Require Import HumaDutPipelineWakeClear.
From Huma Require Import HumaDutPipelineWakeYoung HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBClear
 HumaDutRobDoneRecovery HumaDutNpcDeepMaskBase.
Module PipelineWakeOverlap.
Import ExDiv ExDivSign NpcDeepLdIqDeny PipelineWakeInput WbRobRetained.
Lemma through init env s p q b h :
 DutTrace.legal init env s q -> (S p<q)%nat -> 0<=h<32 ->
 PipelineWakeDivIssue.accepted (fst(s p)) (unit b) ->
 sel (fst(s(S p))) (accept (lane b))=true ->
 (forall j,(p<=j<q)%nat -> MatchDecodeBus.powered (env j)=true) ->
 (forall j,(S p<j<q)%nat -> sel (fst(s j)) (accept (lane b))=false) ->
 Z.testbit (NpcDeepLdIqDivMask.bits (fst(s q)) b) h=true ->
 Z.testbit (PipelineWakeDivIssue.bits (fst(s p)) (unit b)) h=true /\
 forall x,(p<=x<q)%nat -> StqFastTypeQBClear.cleared (fst(s x)) h=false.
Proof.
 induction q as [|q IH];[lia|]. intros L Q B A F R No Bit.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (WbRobCommit.running _ _ _ _ P (NpcDeepLifeWait.power _ _ _ _ P (R q ltac:(lia)))) as W.
 rewrite (PipelineWakeBits.step _ _ _ _ _ h L B W),andb_true_iff,negb_true_iff in Bit. destruct Bit as [Bit Y].
 destruct (Nat.eq_dec q (S p)) as [->|Ne].
 - unfold sel in F. rewrite F in Bit.
   pose proof (PrfEdge.running _ _ _ _ P (NpcDeepLifeWait.power _ _ _ _ (DutEdge.previous _ _ _ _ P) (R p ltac:(lia)))) as U.
   rewrite (PipelineWakeBits.slot _ _ b h U B),(proj1 (loaded _ _ _ U A)),andb_true_iff,negb_true_iff in Bit.
   split;[exact (proj1 Bit)|]. intros x X. destruct (Nat.eq_dec x p) as [->|];[exact (proj2 Bit)|].
   replace x with (S p) by lia. exact Y.
 - unfold sel in No. rewrite (No q ltac:(lia)) in Bit.
   destruct (IH P ltac:(lia) B A F ltac:(intros;apply R;lia) ltac:(intros;apply No;lia) Bit) as [V C].
   split;[exact V|]. intros x X. destruct (Nat.eq_dec x q) as [->|];[exact Y|apply C;lia].
Qed.
Lemma unhurt init env s p q b n :
 DutTrace.legal init env s (S q) -> StqFastTypeQPlain.no_atomic s (S q) ->
 (0<p /\ S p<q)%nat -> (n<128)%nat ->
 PipelineWakeDivIssue.accepted (fst(s p)) (unit b) ->
 CsrPathRowIssue.tag (fst(s p)) (unit b)=Z.of_nat n -> CsrPathRowIssue.fresh s p (unit b) ->
 unallocated s p (S q) n -> RobRecover.resident (fst(s(S q))) n ->
 sel (fst(s(S p))) (accept (lane b))=true ->
 (forall j,(p<=j<q)%nat -> MatchDecodeBus.powered (env j)=true) ->
 (forall j,(S p<j<q)%nat -> sel (fst(s j)) (accept (lane b))=false) ->
 flag (fst(s q)) 89879=false -> sel (fst(s q)) (kill (lane b))=false.
Proof.
 intros L N J X A G F U Res Ac Run No Cl.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 apply (PipelineWakeClear.permitted _ _ H _ Cl).
 intro M. rewrite (NpcDeepMaskBase.decode _ _ H). apply Z.bits_inj. intro h.
 rewrite Z.land_spec,Z.bits_0.
 destruct (Z.eq_dec h (word (fst(s q)) 236989)) as [->|T];[|rewrite Z.pow2_bits_false by lia;apply andb_false_r].
 fold (NpcDeepLdIqDivMask.bits (fst(s q)) b).
 destruct (Z.testbit _ _) eqn:Bit;[|reflexivity].
 pose proof (proj1 (PhysicalPc.get d _ H 236989 5 849 1017 ltac:(vm_compute;auto))) as Bound.
 destruct (through _ _ _ p q b _ P ltac:(lia) Bound A Ac Run No Bit) as [Dep Y].
 destruct (PipelineWakeYoung.excluded init env s p q n (unit b) L N ltac:(lia) X
    ltac:(pose proof (proj1 A);lia) (proj1 (proj2 A)) G F U Res M Dep) as (x&T&Z).
 rewrite (Y x T) in Z. discriminate.
Qed.
End PipelineWakeOverlap.
