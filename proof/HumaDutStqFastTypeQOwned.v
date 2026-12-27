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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPermit HumaDutMemReadyPermit
 HumaDutStqFastTypeOpen HumaDutStqFastTypeScPath HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins
 HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutStqFastTypeQWait HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQLink HumaDutNpcNextGates HumaDutNpcNextExpect HumaDutNpcNextCarry HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb HumaDutSqNextFields HumaDutSqNextEntries HumaDutStqFastTypeQEdge HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqFastTypeQFall HumaDutStqFastTypeQSeen HumaDutStqFastTypeQIssue
 HumaDutStqFastTypeQGrant HumaDutStqFastTypeQAddress HumaDutStqFastTypeQDecoded HumaDutStqFastTypeQCursor
 HumaDutStqFastTypeQLife HumaDutStqFastTypeQTag HumaDutStqFastTypeQPlain HumaDutStqFastTypeQRank
 HumaDutStqFastTypeQSend HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.
Module StqFastTypeQOwned.
Import StqFastTypeQSeen StqFastTypeQOrigin StqFastTypeQLink.
Definition packet env (s:nat->IFF) j h a b :=
 let n:=RobPhysical.index (fst (s j)) h in
 let st:=fst (s a) in
 RobHistory.continuous env s a j n /\ WbRobEdge.replaced st n=true /\
 RobEnqueue.active st b /\ choice st n=Some b /\
 Npc.ty (fst (s j)) h=kind st b /\ StqTrace.qid (fst (s j)) h=lane st b.
Theorem selected start env s j i h :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 RobHistory.redirects env s j -> (h<=i)%nat -> exists a b,(0<a<j)%nat /\ packet env s j h a b.
Proof.
 intros L E R D. destruct (RobHistory.event_source _ _ _ _ _ L E R h D) as [a [C [F _]]].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as [I [_ [_ Z0]]].
 destruct (Z0 h D) as [N [Y _]].
 set (n:=RobPhysical.index (fst (s j)) h) in *.
 destruct (history _ _ _ _ _ _ P N C F) as [b [B [V [X M]]]].
 exists a,b. split.
 - pose proof (proj1 C) as A. destruct a;[|lia].
   pose proof (WbRobRetained.prefix _ _ _ _ O P ltac:(lia)) as U.
   pose proof (WbRobCommit.running _ _ _ _ U (proj1 (proj1 (proj2 C) O ltac:(lia)))) as G.
   exact (False_rect _ (Bool.diff_true_false (eq_trans (eq_sym G) (SqNextGeneration.reset0 _ _ _ U)))).
 - split;[exact C|]. split;[exact F|]. split;[exact B|]. split;[exact V|].
   destruct (Frame.at_edge _ _ _ _ P) as [d H].
   assert (J:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
   assert (K:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
   split.
   + rewrite (SqNextReplay.history _ _ _ _ _ _ P J K) in M. cbn [fst] in M.
     rewrite (proj1 (SqNextFields.fields d _ H h _ _ J K Y)). exact M.
   + rewrite (row _ h ltac:(lia)),Y.
     change (RobPhysical.entry (fst (s j)) n) with (SqNextEntries.entry (fst (s j)) (n mod 8) (n/8)).
     rewrite (SqNextFields.read d _ H _ _ 20 (SqNextEntries.start (n mod 8) (n/8)+27) 6 J K eq_refl).
     exact X.
Qed.
Theorem physical start env s j h a b :
 DutTrace.legal start env s j -> packet env s j h a b -> Npc.ty (fst (s j)) h=6 ->
 let st:=fst (s a) in
 StqTrace.qid (fst (s j)) h=StqFastTypeQIssue.index st b /\
 StqFastTypeQRank.req st b=true /\ SqNextControl.fresh st (StqTrace.qid (fst (s j)) h)=true.
Proof.
 intros L [C [_ [A [_ [Y X]]]]] K st. rewrite Y in K. rewrite X.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ a L ltac:(pose proof (proj1 C);lia))) as [d H].
 destruct (StqFastTypeQDecoded.decoded d st b H A K) as [W U].
 exact (conj (StqFastTypeQAddress.location d st H b (proj1 A) U)
   (conj W (StqFastTypeQAddress.simultaneous d st H b A K))).
Qed.
(* Relate the allocation cursor and the retirement cursor. The only
   response conditions are for a G1 transition in this ROB generation. *)
Definition window (s:nat->IFF) j h a b :=
 let st:=fst (s j) in let n:=RobPhysical.index st h in
 let q:=StqFastTypeQIssue.index (fst (s a)) b in
 q=SqCursor.position st h /\ isolated s a j n /\
 (forall k p,(a<k<j)%nat -> source s k n p -> p=q /\ survives s k j p).
Definition contract env (s:nat->IFF) j i :=
 forall h,(h<=i)%nat -> StqCommit.rob_store (fst (s j)) h=true ->
 Npc.ty (fst (s j)) h=6 /\
 forall a b,packet env s j h a b -> window s j h a b.
Theorem owned start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 RobHistory.redirects env s j -> CsrIrq.taken (fst (s j))=false ->
 contract env s j i -> SqNextPermit.owned s j i.
Proof.
 intros L E R T U h D S0. destruct (U h D S0) as [K B].
 destruct (selected _ _ _ _ _ _ L E R D) as (a & b & _ & Q).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (physical _ _ _ _ _ _ _ P Q K) as [X _].
 destruct (B a b Q) as [M [I W]]. destruct Q as [C [F _]].
 destruct (found _ _ _ _ _ _ _ L E D T K C F I) as (k & p & J & Y).
 destruct (W k p J Y) as [Z0 V].
 split;[exact (eq_trans X M)|]. rewrite X,<- Z0. exact (written _ _ _ _ _ _ _ _ P C J Y V).
Qed.
Theorem ordinary start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 RobHistory.redirects env s j -> LdEnable.trap (fst (s j))=false ->
 StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true ->
 contract env s j i -> StqFastTypeQPlain.no_atomic s j -> SqNextPermit.contract s j i.
Proof.
 intros L E R T S0 B A. exact (StqFastTypeQPlain.ordinary _ _ _ _ _ L E R T S0
  (owned _ _ _ _ _ L E R (proj1 (proj1 (orb_false_iff _ _) T)) B) A).
Qed.
End StqFastTypeQOwned.
