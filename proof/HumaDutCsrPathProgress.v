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
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutGprOpFlow HumaDutGprOpRaw HumaDutGprOpPins HumaDutGprLastImmRaw HumaDutGprLastImmPins
 HumaDutGprLastNormal HumaDutStqFastTypeTree HumaDutStqFastTypePins HumaDutStqFastTypeEval HumaDutStqFastTypeGate HumaDutExAlu.

From Huma Require Import HumaDutLoadHistory HumaDutStqFastTypeFlow HumaDutPc HumaDutCsrPathId HumaDutCsrPathFlow HumaDutCsrPathRaw HumaDutCsrPathField HumaDutCsrNormalImmediate HumaDutNpcDeepFormats HumaDutNpcDeepDecode HumaDutNpcDeepPins.

From Huma Require Import HumaDutGprIqHistory HumaDutCsrPathDecoded HumaDutRobDoneDispatch HumaDutGprOpIqTree
 HumaDutGprOpIqPacket HumaDutGprOpIqRoute HumaDutCsrPathIqFf HumaDutCsrPathIq.
From Huma Require Import HumaDutCsrPathDispatch HumaDutCsrPathLink HumaDutCsrNormalSlotFields HumaDutCsrNormalIssue.

From Huma Require Import HumaDutMatchRead HumaDutCsrPathRename HumaDutGprLastOp HumaDutSqNextReplay HumaDutStqFastTypeLink
 HumaDutGprIqGrant HumaDutCsrPathRequest HumaDutCsrPathWindow HumaDutCsrNormalSlotMux HumaDutCsrNormalSlotHistory HumaDutCsrPathCommit.
From Huma Require Import HumaDutCsrPathAllocation HumaDutCsrPathClassFlow.
From Huma Require Import HumaDutCsrPathElim HumaDutWbRobGroup HumaDutGprIqDispatch HumaDutGprIqLayout.
From Huma Require Import HumaDutCsrPathRowIssue HumaDutCsrPathRowLaunch HumaDutCsrPathClassHistory HumaDutCsrNormalSlotGate.
From Huma Require Import HumaDutCsrPathMux HumaDutGprOpSelect HumaDutGprOpSource HumaDutExAluGpr HumaDutCsrPathRowHistory.
From Huma Require Import HumaDutNpcDeepLifeWindow HumaDutNpcDeepLifeWait
 HumaDutRobDoneRecovery HumaDutRobDoneProgress HumaDutRobDoneStep HumaDutRobDoneOccupancy HumaDutRobDoneSpan
 HumaDutRobDoneCapacity HumaDutRobDoneRetention HumaDutSqNextFields HumaDutSqNextEntries HumaDutCsrPathHead HumaDutWbRobOrigin.
From Huma Require Import HumaDutCsrPathResident HumaDutCsrPathSerialFirst HumaDutCsrPathSerialType
 HumaDutCsrPathRowCsr HumaDutCsrPathClassHistory.
From Huma Require Import HumaDutCsrPathSerialOwner HumaDutCsrNormalBuffer HumaDutCsrNormalHistory.
From Huma Require Import HumaDutTrapPriority HumaDutBankRead HumaDutCsrPathSerialLive.
Module CsrPathProgress.
Lemma masked_zero x:TrapPriority.masked x 0=0.
Proof.
 unfold TrapPriority.masked. change (TrapPriority.clip (Z.land (x mod 4096 mod 4096) 0)=0).
 rewrite Z.land_0_r. reflexivity.
Qed.
Lemma cleared d st : observed d st ->
 CsrNormalBuffer.clear st =
 (BankRead.grant st && CsrNormalBuffer.valid st) || (bitSlice (word st 89888) 7 8=?1).
Proof.
 intro H. unfold CsrNormalBuffer.valid. rewrite <- (BankRead.grant_value _ _ H).
 pose proof (RobFlags.bit_at d st H (Tap 89888 12 (Some 7) 297 954)
    ltac:(vm_compute;repeat constructor;discriminate)) as U.
 pose proof (tap_bit d st H 57254 302 524 ltac:(vm_compute;auto)) as V.
 unfold CsrNormalBuffer.clear. apply (ReadRoute.bit_value d st).
 apply (compute _ _ H 57258 1 306 231 (VExprBinOp VBinBOr
    (node 57254) (tap_expr 1 (Tap 89888 12 (Some 7) 297 954))) _ ltac:(vm_compute;reflexivity)).
 change (ev d st (tap_expr 1 (Tap 89888 12 (Some 7) 297 954)) =
   value 1 (Z.b2z (bitSlice (word st 89888) 7 8 =? 1))) in U. 
 unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits].
 unfold node in *. cbn [evalExpr]. unfold PhysicalGuard.read in V.
 rewrite U,V. destruct (flag st 57254),(bitSlice (word st 89888) 7 8=?1);reflexivity.
Qed.
Lemma quiet d st : observed d st -> flag st 89879=false -> CsrNormalBuffer.clear st=false.
Proof.
 intros H N.
 assert (Q:word st 89888=0).
 { rewrite (TrapPriority.encoded _ _ H),N. unfold TrapPriority.select.
   rewrite masked_zero. reflexivity. }
 rewrite (cleared _ _ H). unfold BankRead.grant. rewrite Q. reflexivity.
Qed.
Definition interrupted t :=
 RobFlags.kind t O=7 /\ flag t 89879=true /\
 (CsrIrq.taken t=true \/ TrapPriority.pages t<>0).
Lemma blocked d st :
 observed d st -> RobFlags.kind st O=7 -> CsrNormalBuffer.valid st=true ->
 CsrNormalBuffer.clear st=false -> flag st 89879=true -> interrupted st.
Proof.
 intros H K V C G. split;[exact K|]. split;[exact G|].
 rewrite (cleared _ _ H),V in C. unfold BankRead.grant in C.
 rewrite (TrapPriority.encoded _ _ H),K,G in C.
 destruct (CsrIrq.taken st);[now left|]. right. intro Y. rewrite Y in C.
 destruct (RobFlags.on st O 12);discriminate C.
Qed.
Definition fired (env:nat->State) (s:nat->IFF) k :=
 exists h,(h<k)%nat /\ flag (fst (s h)) 52768=true /\
 (forall q,(h<=q<k)%nat -> MatchDecodeBus.powered (env q)=true) /\
 CsrPathLink.unflushed s h k.
Lemma witnessed init env s k : DutTrace.legal init env s k ->
 fired env s k -> exists h, CsrPathWindow.live s h k /\ CsrPathLink.unflushed s h k.
Proof.
 intros L (h&T&F&R&C). exists h. split;[|exact C].
 split;[exact T|]. split;[exact F|]. intros q B.
 destruct (MatchDecodeBus.reset _ _ _ _ (WbRobRetained.prefix _ _ _ _ q L ltac:(lia))) as [d [H Y]].
 assert (Z:flag (fst(s q)) 89879=false).
 { destruct (Nat.eq_dec q h) as [->|W];[exact (CsrPathSerialLive.executed _ _ H F)|apply C;lia]. }
 unfold CsrPathWindow.keep. rewrite (quiet _ _ H Z).
 specialize (R q B). unfold flag,word. rewrite (proj2 (Retire.reset_path _ _ _ H Y)),R. reflexivity.
Qed.
Import CsrPathRequest CsrPathLink.
Lemma precedence s h k : (h<k)%nat -> CsrNormalBuffer.issue (fst(s h))=true ->
 (h<=CsrNormalHistory.last s k)%nat.
Proof.
 induction k as [|j IH];intros T Q;[lia|].
 change (h<=(if CsrNormalBuffer.issue (fst(s j)) then j else CsrNormalHistory.last s j))%nat.
 destruct (CsrNormalBuffer.issue (fst(s j))) eqn:Y;[lia|].
 destruct (Nat.eq_dec h j) as [->|N];[congruence|apply IH;[lia|exact Q]].
Qed.
Lemma first s h k :
 unflushed s h k \/ exists q,(h<q<k)%nat /\ unflushed s h q /\ flag (fst(s q)) 89879=true.
Proof.
 induction k as [|k IH];[left;intros q J;lia|].
 destruct IH as [U|(q&Y&R&X)].
 - destruct (Nat.lt_ge_cases h k);[|left;intros q J;lia].
   destruct (flag (fst(s k)) 89879) eqn:G.
   + right. exists k. split;[lia|exact (conj U G)].
   + left. intros q J. destruct (Nat.eq_dec q k) as [->|B];[exact G|apply U;lia].
 - right. exists q. split;[lia|exact (conj R X)].
Qed.
(* At the first flush after a surviving buffered write the original
   CSR is still at the head. Both an ordinary retirement and an illegal
   instruction would clear the write. Only an IRQ or page fault can
   strand the request. *)
Lemma hazard init env s k :
 DutTrace.legal init env s k -> k<>O -> CsrNormalBuffer.valid (fst(s k))=true ->
 let h:=CsrNormalHistory.last s k in
 unflushed s h k \/ exists q,(h<q<k)%nat /\ unflushed s h q /\ interrupted (fst(s q)).
Proof.
 intros L N V h. destruct (first s h k) as [U|(q&J&U&X)];[now left|].
 right. exists q. split;[exact J|]. split;[exact U|].
 destruct (CsrPathWindow.latest _ _ _ _ L N V) as [(T&B&F) W].
 unfold CsrNormalHistory.packet in W. fold h in W,T,B,F.
 pose proof (WbRobRetained.prefix _ _ _ _ q L ltac:(lia)) as P.
 assert (Live:CsrPathWindow.live s h q).
 { split;[lia|]. split;[exact B|]. intros j Y. apply F;lia. }
 pose proof (CsrPathWindow.persist _ _ _ _ _ P Live W) as Valid.
 specialize (F q ltac:(lia)). apply andb_true_iff in F as [R C]. apply negb_true_iff in C.
 destruct (MatchDecodeBus.reset _ _ _ _ P) as [d [H Y]].
 assert (On:MatchDecodeBus.powered (env q)=true).
 { unfold flag,word in R. rewrite (proj2 (Retire.reset_path _ _ _ H Y)) in R.
   destruct (MatchDecodeBus.powered (env q));[reflexivity|discriminate]. }
 exact (blocked _ _ H (proj1 (CsrPathSerialLive.before _ _ _ _ _ P On Live U)) Valid C X).
Qed.
(* A read-only retiring CSR with write-enable still set diagnoses
   the first earlier interrupted command, without a progress hypothesis. *)
Theorem stale init env s k :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in let i:=Slots.slot (env (S k)) in
 Priority.event (env k) (env (S k)) old i -> LdEnable.trap old=false ->
 RobFlags.kind old i=7 -> write (instruction s k old i)=false ->
 CsrNormalBuffer.valid old=true ->
 let h:=CsrNormalHistory.last s k in
 exists q,(h<q<k)%nat /\ unflushed s h q /\ interrupted (fst(s q)).
Proof.
 intros L old i E N K W V h. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (CsrPathCommit.positive _ _ _ _ L E) as NZ.
 destruct (hazard _ _ _ _ P NZ V) as [R|U];[|exact U].
 pose proof (CsrPathSerialLive.issue _ _ _ _ _ L E (fun _ _=>R)) as X.
 pose proof (CsrPathAllocation.sound _ _ _ _ _ L E N
    (CsrPathClassHistory.routed _ _ _ _ _ L E X)) as Q.
 destruct (CsrPathWindow.latest _ _ _ _ P NZ V) as [G Y].
 destruct (Q K h (conj G (or_intror R))) as (_&_&F).
 pose proof (CsrPathLink.issue _ _ _ _ _ _ P G F) as Z.
 unfold CsrNormalHistory.packet in Y. fold old i in Z. rewrite Y,W in Z. discriminate.
Qed.
Definition safe (s:nat->IFF) k old i :=
 RobFlags.kind old i=7 -> CsrNormalBuffer.valid old=true ->
 forall q,(CsrNormalHistory.last s k<q<k)%nat -> ~interrupted (fst(s q)).
(* Only a read-only CSR can retire without overwriting a stale CSR
   command left behind by an interrupt in this RTL snapshot. *)
Definition progress env s k old i x :=
 if candidate x && write x then fired env s k
 else safe s k old i.
Theorem replay init env s k i :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in
 Priority.event (env k) (env (S k)) old i -> LdEnable.trap old=false ->
 let x:=instruction s k old i in progress env s k old i x ->
 complete s k old i x /\ CsrPathSerialLive.clean s k old i.
Proof.
 intros L old E N x D. unfold progress in D. destruct (candidate x && write x) eqn:Q.
 2:{ split;[intros A B;now rewrite A,B in Q|].
     intros K V. pose proof (DutEdge.previous _ _ _ _ L) as P.
     assert (NZ:k<>O).
     { intro T. subst k. destruct E as [_ [Reset _]].
       destruct P as (m & ins & outs & rows & _ & _ & _ & _ & _ & Y & _).
       discriminate (Retire.unique _ _ _ _ _ Reset Y). }
     destruct (hazard _ _ _ _ P NZ V) as [U|(q&J&_&X)].
     - exact U.
     - exfalso. exact (D K V q J X). }
 apply andb_true_iff in Q as [X W]. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (witnessed _ _ _ _ P D) as (h&V&R).
 destruct (CsrPathSerialLive.trace _ _ _ _ _ _ L E V R) as (K&u&p&G&row&[Z [_ Take]]&Put).
 split.
 - intros _ _. split;[exact K|exists h;exact (conj V R)].
 - assert (F:fields (src s h) x).
   { refine (proj2 (CsrPathAllocation.single _ _ _ _ _ _ L E N K (conj V (or_intror R)) X _)).
     intros t m A. destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ P A G) as [<- <-].
     apply (GprIqDispatch.select _ _ _ _ _ _ _ P A
       (proj2 (CsrPathClassHistory.decoded _ _ _ _ _ L E K) _ _ A)).
     exists row,0%nat. split;[exact Z|]. split;[lia|]. split;[reflexivity|exact (conj Put Take)]. }
   pose proof (precedence s h k (proj1 V) (eq_trans (CsrPathLink.issue _ _ _ _ _ _ P V F) W)) as T.
   intros _ _ q B. apply R;lia.
Qed.
End CsrPathProgress.
