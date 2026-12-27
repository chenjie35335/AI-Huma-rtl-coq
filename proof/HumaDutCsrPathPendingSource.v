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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutMatchDispatch HumaDutNpcNextExpect HumaDutNpcNextCond HumaDutCsrIrq.
From Huma Require Import HumaDutWbRobGroup.
From Huma Require Import HumaDutWbRobIssue.
From Huma Require Import HumaDutWbRobClass.
From Huma Require Import HumaDutWbRobOrdinary HumaDutWbRobNonzero HumaDutWbRobEnqueue HumaDutWbRobGeneration HumaDutWbRobExecution HumaDutWbRobRetained HumaDutWbRobTransition HumaDutWbRobEdge HumaDutRobDoneIndex HumaDutStqWrite HumaDutCapture HumaDutCsrPathPendingBit HumaDutCsrPathPendingMask HumaDutCsrPathCompletion.
From Huma Require Import HumaDutStateNextProducer HumaDutExLoadResponse HumaDutExLoadReplay HumaDutExLoadFinal HumaDutExLoadPaths HumaDutExLoadPackets HumaDutWbRob HumaDutWbRobExclusive HumaDutWbRobPacket.
Module CsrPathPendingSource.
Definition reply st a l r :=
 (exists w, In (w,(l,r)) WbRob.mapping /\ WbRobPacket.sent st w=true /\ WbRob.regtag st w=a) \/
 (exists m z, StateNextProducer.mem_result st m a z).
Lemma mem st a c b :
 a<>0 -> In (c,b) (List.combine ExLoadPaths.channels ExLoadFinal.sources) ->
 ExLoadReplay.hit st a c b=true ->
 exists m z, StateNextProducer.mem_result st m a z.
Proof.
 intros A M E. pose proof E as D. unfold ExLoadReplay.hit in D.
 apply andb_true_iff in D as [_ D]. apply Z.eqb_eq in D.
 unfold ExLoadPackets.chosen in D.
 destruct (ExLoadPackets.route _ _ _) as [p|] eqn:P;[|congruence].
 unfold ExLoadResponse.target_tag in D.
 destruct (ExLoadResponse.blocked _ _) eqn:B;[congruence|].
 eexists _,_. exists c,b,p. exact (conj M (conj E (conj P (conj B (conj D (conj eq_refl eq_refl)))))).
Qed.
Lemma selected st a ls cs ss l :
 Forall2 ExLoadPaths.linked ls cs -> Forall2 (ExLoadFinal.checked st) cs ss ->
 In l ls -> ArbIssue.match_tag st a l=true ->
 exists c b, In (c,b) (List.combine cs ss) /\ ExLoadReplay.hit st a c b=true.
Proof.
 intro L. revert ss. induction L as [|x c xs cs T U IH];intros ss F I G;[contradiction|].
 inversion F as [|c' b cs' bs B V];subst. destruct I as [<-|I].
 - exists c,b. split;[now left|]. rewrite <- (ExLoadReplay.enabled _ _ _ _ _ T B). exact G.
 - destruct (IH _ V I G) as (y&z&Y&Z). exists y,z. split;[now right|exact Z].
Qed.
Lemma paired ls rs l r : Forall2 ArbExec.linked ls rs -> In (l,r) (List.combine ls rs) -> ArbExec.linked l r.
Proof.
 intro F. induction F;[contradiction|]. intros [D|I];[inversion D;subst;assumption|auto].
Qed.
Lemma split_routes l r : In (l,r) WbRobExclusive.routes ->
 In l (firstn 4 ArbIssue.lanes) \/ exists w, In (w,(l,r)) WbRob.mapping.
Proof.
 intro I. rewrite <- (firstn_skipn 4 WbRobExclusive.routes) in I.
 apply in_app_iff in I as [I|I].
 - left. apply (in_combine_l _ (firstn 4 ArbExec.routes) _ r). exact I.
 - right. exact (StateNextProducer.lanes _ _ I).
Qed.
Local Opaque ArbIssue.lanes ArbExec.routes ExLoadPaths.channels ExLoadFinal.sources WbRob.mapping.
Theorem source init env s j a l r :
 DutTrace.legal init env s j -> let st:=fst(s j) in a<>0 ->
 In (l,r) WbRobExclusive.routes -> ArbResults.hit st a l r=true -> reply st a l r.
Proof.
 intros L st A I E. destruct (split_routes _ _ I) as [F|(w&M)].
 - right. destruct (paired _ _ _ _ ArbExec.routes_checked I) as [X _].
   assert (D:ArbIssue.match_tag st a l=true).
   { unfold ArbIssue.match_tag,ArbVectors.tag,ArbVectors.fetch. rewrite X.
     unfold ArbResults.hit in E. destruct (flag st PhysicalGuard.running);exact E. }
   destruct (selected _ _ _ _ _ _ ExLoadPaths.attached (ExLoadFinal.on_trace _ _ _ _ L) F D) as (c&b&V&H).
   exact (mem _ _ _ _ A V H).
 - left. exists w. split;[exact M|]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
   rewrite (WbRobPacket.route _ _ _ _ _ _ H M),andb_true_iff,Z.eqb_eq in E. exact E.
Qed.
End CsrPathPendingSource.
