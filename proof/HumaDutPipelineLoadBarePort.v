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
From Huma Require Import HumaDutExLoadMaskCore HumaDutExLoadTree HumaDutExLoadSteps HumaDutExLoadOrder
  HumaDutExLoadAudit HumaDutExLoadTimeline HumaDutExLoadLatest HumaDutExLoadLast
  HumaDutExLoadMux HumaDutExLoadPaths HumaDutExLoadResponse HumaDutExLoadPackets
  HumaDutExLoadFinal HumaDutExLoadQueue HumaDutExLoadObserver HumaDutExLoadWidth
  HumaDutExLoadArray HumaDutExLoadValue HumaStore.
From Huma Require Import HumaDutExLoadOrigin HumaDutExLoadResolve HumaDutPipelineLoadPfCheck HumaDutPipelineLoadPfFold HumaDutPipelineLoadPfFlags HumaDutWbRobLanes HumaDutWbRobLoadFire HumaDutWbRobLoadRows HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobMask HumaDutWbRobTail0 HumaDutWbRobTail1 HumaDutWbRobTail2 HumaDutWbRobTail3 HumaDutWbRobTail4 HumaDutWbRobTail5 HumaDutWbRobTail6 HumaDutWbRobTail7.
From Huma Require Import HumaDutPipelineLoadPfPort HumaDutRobFlags HumaDutExLoadAgIssue HumaDutNpcDeepLdIqLsuFault HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcBankCheck HumaDutNpcDeepLdIqLsuPort HumaDutNpcDeepLdAg.
Module PipelineLoadBarePort.
Import ExLoadMux ExLoadOrigin WbRobLanes PipelineLoadPfPort.
Definition connection b (z:branch) :=
 let c:=fst(fst z) in let e:=fst(fst(snd(fst z))) in
 let ' ((((((_,a),p),f),g),u),v):=binding c in
 id(address (lane b))=id(out(rob c)) /\ atwidth (ld c) 1 /\
 proper 1 (t (ExLoadResponse.entry e) 185 68) /\
 drives v 1 (VExprCond (op (ld c)) (tap_expr 1 (t (ExLoadResponse.entry e) 185 68)) (RV.lit 1 0)) /\
 forall st,PipelineLoadPfFlags.fault st b=flag st (id v).
Lemma table:Forall2 connection [9;8;7;6]%nat branches.
Proof. do 4 (apply Forall2_cons;[vm_compute;repeat constructor;discriminate|]). constructor. Qed.
Lemma find b:(6<=b<10)%nat -> exists z, In z branches /\ connection b z.
Proof.
 intro I. assert (Y:In b [9;8;7;6]%nat) by (cbn;lia).
 pose proof table as T. revert Y. induction T;[contradiction|].
 intros [->|X];[exists y;split;[now left|exact H]|].
 destruct (IHT X) as (z&U&A). exists z. split;[now right|exact A].
Qed.
Lemma witness init env s k n b:
 DutTrace.legal init env s k ->
 (6<=b<10)%nat -> let st:=fst(s k) in word st (id(address (lane b)))=Z.of_nat n ->
 PipelineLoadPfFlags.fault st b=true ->
 exists q,0<=q<64 /\ NpcDeepLdAg.sent st q=true /\ LdOwnerRead.index st q=Z.of_nat n /\ NpcDeepLdIqLsuFault.failed st q=true.
Proof.
 intros L I st Addr PF.
 destruct (find _ I) as [[[c e] z] [B K]].
 unfold connection in K. cbn [fst snd] in K. destruct (binding c) as [[[[[[h a] p] f] g] u] v].
 destruct K as (A&W&Proper&D&R).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (zip st _ _ _ (ExLoadFinal.on_trace _ _ _ _ L) (ExLoadObserver.on_trace _ _ _ _ L)) as Z.
 destruct (proj1 (Forall_forall _ _) Z _ B) as [[(_&_&_&_&V&_) _] [Range [Packet _]]].
 pose proof (RobFlags.bit_at d st H _ Proper) as Bit.
 pose proof (tap_bit d st H _ _ _ W) as Live.
 change (PhysicalGuard.read d st (id(ld c)) (flag st (id(ld c)))) in Live.
 assert (Read:PhysicalGuard.read d st (id v) (flag st (id(ld c)) && (pick st 1 (t (ExLoadResponse.entry (fst(fst e))) 185 68)=?1))).
 { apply (compute d st H _ _ _ _ _ _ D). unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr].
   unfold ev in Bit. unfold PhysicalGuard.read in Live. rewrite Live,Bit.
   destruct (flag st (id(ld c))),(pick st 1 _=?1);reflexivity. }
 rewrite R,(ReadRoute.bit_value _ _ _ _ Read) in PF. destruct (andb_prop _ _ PF) as [Ld F].
 destruct (NpcDeepLdIqLsuPort.sent _ _ _ _ c e L (in_combine_l _ _ _ _ B) Ld) as (Q&Sent&Ix).
 exists (ExLoadQueue.address st (snd e)). split;[exact Q|split;[exact Sent|split]].
 - rewrite A in Addr. cbn [fst snd] in V. unfold ExLoadPackets.chosen,ExLoadPackets.route in V.
   rewrite Ld in V. rewrite <-Addr,V. exact Ix.
 - change ((bitSlice (word st (id (ExLoadResponse.entry (fst(fst e))))) 68 69 =?1)=true) in F.
   pose proof (ExLoadArray.fields _ Range) as Fields. unfold ExLoadArray.layout in Fields. rewrite !andb_true_iff in Fields.
   cbn [fst snd] in Packet,Range,Fields. rewrite Packet,(ExLoadArray.field_value _ _ 68 10 1 1 Range (proj2 Fields) ltac:(lia) ltac:(lia)) in F.
   unfold NpcDeepLdIqLsuFault.failed,flag,LdOwnerRead.ff. apply Z.eqb_eq. apply Z.eqb_eq in F.
   pose proof (proj1 (forallb_forall _ _) NpcDeepLdIqLsuFault.valid (Z.to_nat (ExLoadQueue.address st (snd e))) ltac:(apply in_seq;lia)) as C.
   unfold NpcDeepLdIqLsuFault.test in C. rewrite Z2Nat.id in C by lia. cbv zeta in C.
   pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ (NpcBankCheck.width_ok _ _ _ (proj2 (andb_prop _ _ C))))) as B0.
   rewrite Z.mod_small in F by exact B0. exact F.
Qed.
End PipelineLoadBarePort.
