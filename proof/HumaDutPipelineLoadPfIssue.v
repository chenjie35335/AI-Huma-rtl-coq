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
Module PipelineLoadPfIssue.
Import ExLoadMux ExLoadSteps ExLoadAudit ExLoadOrigin PipelineLoadPfCheck WbRobRest WbRobLanes PipelineLoadPfPort.
Local Opaque rows branches ExLoadOrder.stages operations ExLoadArray.base.
Lemma branch_of x p b:In (x,p) rows -> act p=Write b -> exists z,In z branches /\ pins (x,p) z.
Proof.
 intros I W. rewrite <-(firstn_skipn 8 rows) in I. apply in_app_iff in I as [I|I].
 - pose proof (proj1 (Forall_forall _ _) clears (x,p) I) as C. cbn [snd] in C. now rewrite W in C.
 - pose proof PipelineLoadPfPort.table as T. revert I. induction T as [|u v xs ys E R IH];[contradiction|].
   intros [->|N];[exists v;split;[now left|exact E]|].
   destruct (IH N) as (z&B&D). exists z. split;[now right|exact D].
Qed.
Lemma granted d st x c a b f g u w:observed d st ->
 gate x c a b f g ->
 drives u 1 (VExprUniOp VUniNeg (RV.resize 1 (op b))) ->
 drives w 1 (VExprBinOp VBinBAnd (op a) (op u)) ->
 flag st (id (trigger x))=true -> flag st (id(ld c))=true /\ flag st (id w)=true.
Proof.
 intros H (I&F&L&A&B&T) D J X.
 pose proof (tap_bit _ _ H _ _ _ I) as R.
 pose proof (tap_bit _ _ H _ _ _ F) as S0.
 pose proof (logical _ _ H _ _ _ _ _ A R (tap_bit _ _ H _ _ _ L)) as V.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ B S0) as E.
 pose proof (logical _ _ H _ _ _ _ _ T V E) as W.
 rewrite (ReadRoute.bit_value _ _ _ _ W),!andb_true_iff,negb_true_iff in X. destruct X as [[Z Y] P].
 split;[exact Y|]. rewrite Z in R. rewrite P in S0.
 assert (U:PhysicalGuard.read d st (id u) true).
 { apply (compute d st H _ _ _ _ _ _ D). unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr].
   unfold PhysicalGuard.read in S0. rewrite S0. reflexivity. }
 apply (ReadRoute.bit_value d st (id w) true). apply (compute d st H _ _ _ _ _ _ J).
 unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr]. unfold PhysicalGuard.read in R,U. rewrite R,U. reflexivity.
Qed.
Theorem excluded init env s k n b :
 DutTrace.legal init env s k -> (n<128)%nat ->
 let st:=fst(s k) in ExLoadLast.issued st (Z.of_nat n) b ->
 PipelineLoadPfFold.all st (suffix (WbRobEdge.entry n)) ->
 NpcDeepLdIqLsuFault.failed st (ExLoadAgIssue.slot st b)=false.
Proof.
 intros L N st [_ [p [V W]]] Safe.
 destruct (ExLoadOrigin.included _ _ _ _ _ V) as [x [X [G Q]]].
 destruct (branch_of x p b X W) as [z [B T]].
 unfold pins in T. cbv zeta in T. match type of T with context [PipelineLoadPfPort.binding ?c] => destruct (PipelineLoadPfPort.binding c) as [[[[[[g a] y] f] w] u] v] end.
 unfold pin_data in T. cbv beta iota zeta in T. destruct T as (K&A&M&D&U&J&Proper&Y&R). cbn [fst snd] in M,A,D. rewrite W in M.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (granted _ _ _ _ _ _ _ _ _ _ H D U J G) as [LD Pulse].
 assert (Addr:word st (id(address (lane g)))=Z.of_nat n).
 { unfold ExLoadMask.target in Q. rewrite A in Q. exact Q. }
 pose proof (written _ _ _ _ H N K Safe Pulse Addr) as F. rewrite R in F.
 pose proof (RobFlags.bit_at d st H _ Proper) as Bit.
 pose proof (tap_bit d st H _ _ _ (proj1 (proj2 (proj2 D)))) as Live. change (flag st (id(ld(fst(fst z))))=true) in LD. change (PhysicalGuard.read d st (id(ld(fst(fst z)))) (flag st (id(ld(fst(fst z)))))) in Live. rewrite LD in Live.
 assert (Read:PhysicalGuard.read d st (id v) (pick st 1 (t (ExLoadResponse.entry (fst(fst(snd(fst z))))) 185 68)=?1)).
 { apply (compute d st H _ _ _ _ _ _ Y). unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr].
   unfold ev in Bit. unfold PhysicalGuard.read in Live. destruct z as [[chan e] rr]. cbn [fst snd] in Live,Bit |- *. rewrite Live,Bit.
   destruct (pick st 1 _=?1);reflexivity. }
 change (flag st (id v)=false) in F. rewrite (ReadRoute.bit_value _ _ _ _ Read) in F.
 pose proof (zip st _ _ _ (ExLoadFinal.on_trace _ _ _ _ L) (ExLoadObserver.on_trace _ _ _ _ L)) as Z.
 destruct (proj1 (Forall_forall _ _) Z z B) as [_ (Range&Packet&_)].
 unfold ExLoadAgIssue.slot. rewrite M. change (NpcDeepLdIqLsuFault.failed st (ExLoadResolve.index st (ExLoadObserver.history (snd z)))=false). rewrite (proj1 (Forall_forall _ _) (ExLoadResolve.mapped st) _ B).
 change ((bitSlice (word st (id (ExLoadResponse.entry (fst(fst(snd(fst z))))))) 68 69 =?1)=false) in F.
 pose proof (ExLoadArray.fields _ Range) as Fields. unfold ExLoadArray.layout in Fields. rewrite !andb_true_iff in Fields.
 destruct z as [[chan e] rr]. cbn [fst snd] in F,Packet,Range,Fields |- *. rewrite Packet,(ExLoadArray.field_value _ _ 68 10 1 1 Range (proj2 Fields) ltac:(lia) ltac:(lia)) in F.
 unfold NpcDeepLdIqLsuFault.failed,flag,LdOwnerRead.ff. apply Z.eqb_neq. apply Z.eqb_neq in F. intro C. rewrite C in F. contradiction.
Qed.
End PipelineLoadPfIssue.
