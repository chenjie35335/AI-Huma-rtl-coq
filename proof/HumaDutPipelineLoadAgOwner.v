From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutNpcDeepLdSample HumaDutWbRobRetained.
Import WbRobRetained.
From Huma Require Import HumaDutStqWrite HumaDutNpcDeepLdArrival HumaDutLdOwnerHistory.
Import NpcDeepLdSample.
From Huma Require Import HumaDutNpcDeepLdWindow HumaDutStqFastTypeQPlain.
Import NpcDeepLdWindow NpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepLdIqUnique.

From Huma Require Import HumaDutNpcDeepLdIqGuard.
Import StqWrite LdOwnerHistory NpcDeepLdIqGuard.

From Huma Require Import HumaDutWbRobNonzero.

Import WbRobRetained NpcDeepLdWindow.

From Huma Require Import HumaDutNpcDeepLdIqActiveAge HumaDutNpcDeepLdIqRelease
 HumaDutNpcDeepLdIqReturn HumaDutPipelineJoint HumaDutPipelineCoverage HumaDutLdOwnerHistory.
From Huma Require Import HumaDutExLoadLast HumaDutExLoadResolve.

From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadOrigin HumaDutExLoadObserver.

From Huma Require Import HumaDutPipelineLoadAgDecode HumaDutPipelineLoadAgLatch HumaDutPipelineAgPacket
 HumaDutPipelineLoadPaAccept HumaDutCsrPathFlow HumaDutCsrPathIqRs1 HumaDutExLoadAgIssue
 HumaDutNpcDeepLdIqLsuPort HumaDutNpcDeepLdAg HumaDutExLoadAgHistory HumaDutExLoadAgFinal HumaDutNpcDeepLdSample.
From Huma Require Import HumaDutNpcDeepLdIqAgAge HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepSrcFlow.
Module PipelineLoadAgOwner.
Import ExLoadResolve ExLoadOrigin ExLoadAgIssue.
Local Opaque branches.
Lemma sent start env snapshots k q b :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in
  ExLoadLast.issued st q b ->
  NpcDeepLdAg.sent st (slot st b)=true.
Proof.
  intros L st [_ [p [V W]]].
  destruct (ExLoadOrigin.included _ _ _ _ _ V) as [x [N [G Q]]].
  destruct (pick_branch x p b N W) as [z [B K]].
  destruct K as [A [D [U [i [f [r [t E]]]]]]].
  cbn [fst snd] in A,U,E. rewrite W in U.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (ExLoadOrigin.selected d st _ _ _ _ _ _ H E G) as Y.
  unfold slot. rewrite U. change (NpcDeepLdAg.sent st (index st (ExLoadObserver.history (snd z)))=true). rewrite (proj1 (Forall_forall _ _) (mapped st) _ B).
  destruct z as [[c e] z]. exact (proj1 (proj2 (NpcDeepLdIqLsuPort.sent _ _ _ _ c e L (in_combine_l _ _ _ _ B) Y))).
Qed.
Definition issued env (s:nat->IFF) a q h m i :=
 PipelineLoadAgDecode.routed env s h m (Nat.pred a) /\
 (i<4)%nat /\
 NpcDeepLdSample.iqfire (fst(s(Nat.pred a))) (PipelineAgPacket.lane i)=true /\
 StqWrite.cut (PipelineLoadAgLatch.iq (fst(s(Nat.pred a))) i) 151 7=CsrPathIqRs1.wb (fst(s h)) m /\
 StqWrite.cut (PipelineLoadAgLatch.iq (fst(s(Nat.pred a))) i) 125 1=NpcDeepSrcFlow.wb NpcDeepSrcFlow.Src (fst(s h)) m /\
 PipelineLoadPaAccept.va (fst(s a)) q=(PipelineLoadAgLatch.rs (fst(s(Nat.pred a))) i+
   CsrPathFlow.wb CsrPathFlow.Imm (fst(s h)) m) mod 2^32 /\
 snd(ExLoadAgFinal.source s a q)=CsrPathFlow.wb CsrPathFlow.Fn3 (fst(s h)) m.
Theorem writer init env s j n b :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 ExLoadLast.issued (fst(s j)) (Z.of_nat n) b ->
 let q:=slot (fst(s j)) b in
 exists h m a i, ExLoadAgHistory.paired s j q (S h) a /\
 WbRobNonzero.allocated_lane s (S j) n h m /\ issued env s a q h m i.
Proof.
 intros L B X q.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 assert (J:(0<j)%nat).
 { destruct j;[|lia]. destruct X as [X _]. rewrite (ExLoadLast.reset_zero _ _ _ K) in X. discriminate. }
 destruct (ExLoadAgIssue.owner _ _ _ _ _ _ K X) as [Q E]. fold q in Q,E.
 pose proof (sent _ _ _ _ _ _ K X) as Sent. fold q in Sent.
 destruct (NpcDeepLdIqAgAge.origin _ _ _ _ q n L B J Q Sent E) as (k&a&Y&P&Index&_).
 assert (Iso:NpcDeepLdIqUnique.isolated s (S j)).
 { apply (NpcDeepLdIqActiveAge.reduce _ _ _ _ L B). apply NpcDeepLdIqRelease.reduce.
   exact (proj2 (NpcDeepLdIqReturn.maintained _ _ _ _ L B
     (PipelineJoint.sufficient _ _ _ _ L B (proj1 (PipelineCoverage.combined _ _ _ _ L B))))). }
 pose proof (NpcDeepLdIqActiveAge.maintained _ _ _ _ _ L B Iso Q) as Active.

 destruct (generation _ _ _ _ q j n L ltac:(lia) Q Active (proj1 (andb_prop _ _ Sent)) E) as (r&W&Live&U).
 pose proof (proj1 Y) as R. rewrite (recent _ _ _ _ W) in R. inversion R;subst r.
 pose proof (proj2 (allocation _ _ _ _ _ _ _ K Q W E)) as Alloc.
 pose proof (ExLoadAgFinal.allocation _ _ _ _ _ Y) as A.
 pose proof Y as [_ [T [J0 [Ac _]]]].
 pose proof (prefix _ _ _ _ (S a) L ltac:(lia)) as La.
 assert (Na:StqFastTypeQPlain.no_atomic s (S a)) by (intros t l H;apply B;lia).
 destruct (PipelineLoadAgDecode.find _ _ _ _ _ La Na Q ltac:(lia) Ac) as (h&m&i&Ev&D).
 pose proof (DutEdge.previous _ _ _ _ La) as Ka.
 pose proof (proj1 (NpcDeepLdIqGuard.issued_once _ _ _ _ L (NpcDeepLdIqLsuBack.guards _ _ _ _ L B)
   a ltac:(lia) q Q (NpcDeepLdArrival.prior _ _ _ _ _ Ka Q ltac:(lia) Ac) (S h) m ltac:(lia) Ev)) as A0.
 rewrite A in A0. inversion A0;subst k.
 destruct Ev as (Tm&[F _]&_&ZY&_).
 rewrite <- (LdOwnerHistory.reconstructed _ _ _ _ _ Ka Q) in ZY.
 exists h,m,a,i. split;[exact Y|]. split;[|exact D].
 split;[split;[lia|exact (conj Alloc U)]|].
 exact (conj F (eq_trans (f_equal (@fst Z Z) ZY) Index)).
Qed.
End PipelineLoadAgOwner.
