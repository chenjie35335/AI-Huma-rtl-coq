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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.
From Huma Require Import HumaDutMatchDiagTrace HumaDutStq.
Import StqPack LoadLogic MatchFtq.
From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BMask HumaDutMatchF2BRead HumaDutMatchF2BEdge HumaDutMatchHold HumaDutMatchSource.
From Huma Require Import HumaDutIqCount HumaDutIqCountEdge HumaDutMatchDecodeBus.
From Huma Require Import HumaDutFifoHistory HumaDutWalkNextIqStep HumaDutWalkNextIqOrigin HumaDutWalkNextIqRead.
From Huma Require Import HumaDutSlots HumaDutWalkNextBareLive HumaDutReadRoute  HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutWalkNextBareTrace HumaDutWalkNextIqRoute.
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutMatchPipeEdge.
From Huma Require Import HumaDutPtabCount HumaDutPtabCountEdge HumaDutFrontFlow.
From Huma Require Import HumaDutFifoOrder HumaDutFrontBalance HumaDutPtabBound
 HumaDutPtabFlow HumaDutIqOccupied HumaDutFrontIq HumaDutFrontPacket.
From Huma Require Import HumaDutPipelineOrder HumaDutNpcDeepJalFaLaunch HumaDutNpcDeepJalFifoBase.
From Huma Require Import HumaDutFifoRank HumaDutFaCount HumaDutNpcDeepJalFaLife HumaDutNpcDeepJalFaOrder HumaDutNpcDeepJalFaShape HumaDutNpcDeepJalFaRows HumaDutNpcDeepJalFaPointers HumaDutNpcDeepJalFaOrigin HumaDutFrontOrder.
From Huma Require Import HumaDutFrontRank HumaDutPtabIssue.
Module PipelineFrontPush.
Import MatchFront MatchDecodeBus PtabCount.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Let st:=cycle s.
Let pops:=FrontRank.PtabPops s.
Let credit a:=pops a+size (st a).
Let offered:=FifoOrder.item 16 (fun k=>read_ptr (st k)) (fun k=>size (st k))
 (PtabFlow.stored s) (fun k=>push (st k)).
Definition live a b:=forall x,(a<=x<b)%nat -> powered (env x)=true /\ clear (st x)=false.
Lemma base j: DutTrace.legal init env s j ->
 push (st j)=true -> clear (st j)=false.
Proof.
 intro L. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite (proj1 (PtabIssue.pins d (st j) H)),andb_true_iff,negb_true_iff. tauto.
Qed.
Lemma increment j:pops (S j)=pops j+Z.b2z (take (st j)).
Proof. reflexivity. Qed.
Lemma trace j p : DutTrace.legal init env s j -> (0<p<=j)%nat ->
 forall i,offered j i p -> live p j /\ pops j+i=credit p.
Proof.
 induction j as [|j IH];intros L P i O;[lia|].
 destruct O as [Row|[E [_ D]]].
 2:{ subst p. split;[intros x A;lia|unfold credit;rewrite E;reflexivity]. }
 destruct Row as [B W]. pose proof (proj1 (NpcDeepJalFaLaunch.stored _ _ _ _ W)) as J.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 assert (R:powered (env j)=true /\ clear (st j)=false).
 { pose proof (proj1 (PtabCountEdge.transition _ _ _ _ L)) as T.
   change (size (st (S j))=if powered (env j) then count (st j) else 0) in T.
   change (0<=i<size (st (S j))) in B. rewrite T in B.
   destruct (powered (env j));[split;[reflexivity|]|lia].
   unfold count in B. destruct (clear (st j)) eqn:C;[|reflexivity].
   assert (X:push (st j)=false) by (destruct (push (st j)) eqn:V;[rewrite (base j K V) in C;discriminate|reflexivity]).
   unfold take in B. rewrite C,andb_false_r,X in B. change (0<=i<0) in B. lia. }
 pose proof (FrontRank.PtabStep _ _ _ _ i p L ltac:(lia) (conj B W)) as Y.
 fold st in Y. rewrite (proj2 R),Z.add_0_r in Y.
 destruct (IH K ltac:(lia) _ Y) as [A D].
 split;[intros x F;destruct (Nat.eq_dec x j) as [->|N];[exact R|apply A;lia]|].
 rewrite increment. lia.
Qed.
Lemma head j p : DutTrace.legal init env s j -> (0<p)%nat ->
 IqCount.take (st j)=true -> PtabFlow.source s j=Some p ->
 (p<=j)%nat /\ push (st p)=true /\ live p j /\ clear (st j)=false /\ pops j=credit p.
Proof.
 intros L P T O. destruct (NpcDeepJalFaLaunch.pushed _ _ _ O) as [B X].
 destruct j;[lia|]. destruct (FrontOrder.PtabHead _ _ _ _ _ L T O) as [V Y].
 destruct (trace _ p L ltac:(lia) _ Y) as [A D]. rewrite Z.add_0_r in D.
 exact (conj B (conj X (conj A (conj (proj1 (PtabFlow.permits _ V)) D)))).
Qed.
Lemma step j : DutTrace.legal init env s (S j) -> (0<j)%nat ->
 powered (env j)=true -> clear (st j)=false ->
 credit (S j)=credit j+Z.b2z (push (st j)).
Proof.
 intros L J R C. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (proj2 (proj2 (FrontBalance.sizes d (st j) H))) as X.
 assert (Y:size (st j)<=15) by (destruct j;[lia|exact (PtabBound.capacity _ _ _ _ P)]).
 pose proof (proj1 (PtabCountEdge.transition _ _ _ _ L)) as T.
 change (size (st (S j))=if powered (env j) then count (st j) else 0) in T.
 unfold credit. rewrite increment,T,R. unfold count. rewrite C,Z.mod_small.
 - lia.
 - pose proof (PtabFlow.permits (st j)) as V.
   destruct (take (st j)),(push (st j));cbn [Z.b2z] in *;intuition lia.
Qed.
Lemma monotone a b : DutTrace.legal init env s b -> (0<a<=b)%nat ->
 live a b -> credit a<=credit b.
Proof.
 induction b as [|b IH];intros L B V;[lia|].
 destruct (Nat.eq_dec a (S b)) as [->|N];[lia|].
 destruct (V b ltac:(lia)) as [R C].
 rewrite (step _ L ltac:(lia) R C).
 specialize (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) ltac:(intros x X;apply V;lia)).
 pose proof (PtabBound.number (push (st b))). lia.
Qed.
Lemma pops_gap k b : DutTrace.legal init env s b -> (k<b)%nat ->
 IqCount.take (st k)=true ->
 (forall a,(k<a<b)%nat -> IqCount.take (st a)=false) -> pops b=pops k+1.
Proof.
 induction b as [|b IH];intros L K V T;[lia|].
 rewrite increment. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 rewrite (PtabFlow.synchronized d (st b) H).
 destruct (Nat.eq_dec k b) as [->|N].
 - rewrite V;reflexivity.
 - rewrite (T b ltac:(lia)),(IH P ltac:(lia) V ltac:(intros;apply T;lia)),Z.add_0_r. reflexivity.
Qed.
Theorem pair j w x h k t p y g b u q :
 DutTrace.legal init env s j ->
 (w<=j)%nat -> FrontPacket.path env s w x h k t p -> FrontPacket.path env s j y g b u q ->
 (k<b)%nat ->
 (forall a,(k<a<b)%nat -> IqCount.take (st a)=false) ->
 (forall a,(k<=a<b)%nat -> powered (env a)=true) ->
 (forall a,(k<a<=b)%nat -> clear (st a)=false) ->
 (p<q)%nat /\ (forall a,(p<a<q)%nat -> push (st a)=false) /\
 (forall a,(p<=a<q)%nat -> powered (env a)=true) /\
 (forall a,(p<=a<=q)%nat -> clear (st a)=false).
Proof.
 intros L Limit X Y K T R C.
 destruct (FrontOrder.linked _ _ _ _ _ _ _ _ _ (WalkOrigin.prefix _ _ _ _ w L Limit) X) as (J&U&D&A).
 destruct (FrontOrder.linked _ _ _ _ _ _ _ _ _ L Y) as (_&V&E&B).
 destruct X as (_&X&P&_). destruct Y as (_&Y&Q&_).
 pose proof (proj2 (FrontOrder.paired init env s j k b t u p q L ltac:(lia) U V D E A B)) as O.
 pose proof (WalkOrigin.prefix _ _ _ _ b L ltac:(lia)) as Lb.
 destruct (head _ _ (WalkOrigin.prefix _ _ _ _ k L ltac:(lia)) P U A) as (G&W&F&Clear&Z).
 destruct (head _ _ Lb Q V B) as (G'&_&_&_&Z').
 assert (M:live p b).
 { intros a H. destruct (Nat.lt_ge_cases a k) as [I|I].
   - exact (F a ltac:(lia)).
   - split;[apply R;lia|]. destruct (Nat.eq_dec a k) as [->|N];[exact Clear|apply C;lia]. }
 split;[exact O|]. split.
 - intros a H. pose proof (pops_gap k b Lb K U T) as Gap.
   destruct (M p ltac:(lia)) as [Rp Cp]. destruct (M a ltac:(lia)) as [Ra Ca].
   pose proof (step p (WalkOrigin.prefix _ _ _ _ (S p) Lb ltac:(lia)) P Rp Cp) as S1.
   pose proof (step a (WalkOrigin.prefix _ _ _ _ (S a) Lb ltac:(lia)) ltac:(lia) Ra Ca) as S2.
   pose proof (monotone (S p) a (WalkOrigin.prefix _ _ _ _ a Lb ltac:(lia))
     ltac:(lia) ltac:(intros r D0;apply M;lia)) as M1.
   pose proof (monotone (S a) q (WalkOrigin.prefix _ _ _ _ q Lb ltac:(lia))
     ltac:(lia) ltac:(intros r D0;apply M;lia)) as M2.
   rewrite W in S1. destruct (push (st a));[cbn [Z.b2z] in S1,S2;lia|reflexivity].
 - split;intros a H.
   + exact (proj1 (M a ltac:(lia))).
   + destruct (Nat.eq_dec a b) as [->|N];[apply C;lia|exact (proj2 (M a ltac:(lia)))].
Qed.
End Trace.
End PipelineFrontPush.
