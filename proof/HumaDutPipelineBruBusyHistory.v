From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutRetire.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchExtract HumaDutMatchTree
 HumaDutMatchFtqLogic HumaDutStqWrite.

From Huma Require Import HumaDutNpcDeepIqLayout HumaDutNpcDeepIqStage HumaDutGprOpIqPacket.

From Huma Require Import HumaDutCsrPathIqSrcFf.
From Huma Require Import HumaDutPipelineBranchFields HumaDutCsrPathIqSrc HumaDutNpcDeepIqHistory
 HumaDutNpcDeepIqActive HumaDutNpcDeepIqRead HumaDutNpcDeepIqWrite HumaDutNpcDeepIqRoute
 HumaDutPipelineIssue HumaDutRobDoneIssueData HumaDutNpcDeepIqTree HumaDutNpcDeepSrcPins
 HumaDutCsrPathIqRs1 HumaDutStqFastTypeQBDTag.
From Huma Require Import HumaDutGprIqMask HumaDutPipelineBranchRead
 HumaDutPipelineBruBusyEdge HumaDutPipelineBruBusyBus HumaDutPipelineBruBusyIssue.
Module PipelineBruBusyHistory.
Import MatchTree MatchExtract NpcDeepIqLayout NpcDeepIqStage CsrPathIqSrcFf CsrPathIqSrc.
Import PipelineBruBusyEdge PipelineBruBusyBus.
Definition dispatched (b:bool) (s:nat->IFF) t l:=
 cut (word (fst(s(S t))) (NpcDeepIqLayout.port l)) (if b then 147 else 154) 7.
Lemma addr (b:bool) d st i : observed d st -> (i<32)%nat ->
 cut (held st i) (if b then 144 else 151) 7=tag b st i.
Proof.
 intros H I. destruct (NpcDeepIqLayout.fields _ I) as [G W].
 unfold held. destruct b.
 - exact (MatchExtract.full _ _ _ 144 7 _ H G ltac:(lia) ltac:(lia) ltac:(rewrite W;lia)
    (PipelineBranchFields.position i Tag2)
    (proj1 (PhysicalPc.get _ _ H _ _ _ _ (PipelineBruBusyBus.width true _ I)))).
 - exact (MatchExtract.full _ _ _ 151 7 _ H G ltac:(lia) ltac:(lia) ltac:(rewrite W;lia)
    (PipelineBranchFields.position i Tag1)
    (proj1 (PhysicalPc.get _ _ H _ _ _ _ (PipelineBruBusyBus.width false _ I)))).
Qed.
Lemma history b init env s t l j i :
 DutTrace.legal init env s j -> PipelineIssue.bound 32 active s t j i ->
 GprIqMask.owner (fst(s(S t))) (put i) 5 l ->
 (forall u,(S t<=u<j)%nat -> flag (fst (s u)) PhysicalGuard.running=true) ->
 tag b (fst(s j)) i=dispatched b s t l /\
 (waiting b (fst(s j)) i=false ->
 PipelineBruBusyEdge.incoming b (fst(s(S t))) i=false \/ exists p,(S t<p<j)%nat /\ awakened (fst(s p)) (dispatched b s t l)=true).
Proof.
 induction j as [|j IH];intros L [K [I R]] X P;[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as T.
 destruct (MatchDecodeBus.reset _ _ _ _ T) as [d [H B]].
 destruct (Frame.at_edge _ _ _ _ L) as [e Y].
 pose proof (P j ltac:(lia)) as Run.
 assert (Power:MatchDecodeBus.powered (env j)=true).
 { pose proof (proj2 (Retire.reset_path _ _ _ H B)) as Z.
   unfold flag,word in Run. rewrite Z in Run.
   destruct (MatchDecodeBus.powered _);[reflexivity|discriminate]. }
 pose proof (PipelineBranchRead.step _ _ _ _ _ L I Run (if b then Tag2 else Tag1)) as A.
 assert (A0:cut (held (fst(s(S j))) i) (if b then 144 else 151) 7=
   cut (if active (fst(s j)) i then word (fst(s j)) (id (fresh i)) else held (fst(s j)) i)
   (if b then 144 else 151) 7) by (destruct b;exact A).
 rewrite (addr b _ _ _ Y I) in A0.
 pose proof (edge b _ _ _ _ _ L I Power) as E. cbv zeta in E.
 destruct (Nat.eq_dec j (S t)) as [J|J].
 - subst j. pose proof (NpcDeepIqActive.fire _ _ _ _ H I X) as F.
   rewrite F in E,A0. split;[|intros Z;left;congruence].
   unfold fresh in A0. rewrite (NpcDeepIqWrite.write _ _ _ _ H I X) in A0.
   destruct b; rewrite GprOpIqPacket.high in A0 by lia; exact A0.
 - destruct (IH T ltac:(split;[lia|split;[exact I|intros;apply R;lia]]) X ltac:(intros;apply P;lia)) as [Tag Reason].
   rewrite (R j ltac:(lia)) in E,A0.
   split.
   + rewrite (addr b _ _ _ H I) in A0. exact (eq_trans A0 Tag).
   + rewrite E. destruct (picked b (fst(s j)) i) eqn:D.
     * intro. right. exists j. split;[lia|]. rewrite (select b _ _ _ H I),Tag in D. exact D.
     * cbn [negb]. rewrite andb_true_r,orb_false_iff. intros [U _].
       destruct (Reason U) as [Z|(p&V&Z)];[left;exact Z|right;exists p;split;[lia|exact Z]].
Qed.
End PipelineBruBusyHistory.
