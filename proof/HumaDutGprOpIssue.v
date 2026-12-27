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
From Huma Require Import HumaDutGprLast HumaDutGprLastIssue HumaDutGprLastAlu HumaDutGprLastTrace
 HumaDutGprLastPath HumaDutExAlu.
From Huma Require Import HumaDutGprLastCommit HumaDutGprLastNormal HumaDutGprLastElimTrace.
From Huma Require Import HumaDutGprLastOp HumaDutGprOpSource HumaDutGprOpFlow HumaDutStatusBits.
Module GprOpIssue.
Import WbRob WbRobNonzero WbRobRetained WbRobTransition GprLastPath GprOpFlow GprOpSource StatusBits.
(* Any integer packet can be compared with its dispatch slot independently
   of its instruction or the semantic result of executing that instruction. *)
Definition forwarded u d m :=
 field u 0 5=word d (alu m) /\ field u 114 3=word d (ren Fn3 m) /\
 field u 107 7=word d (ren Fn7 m) /\ field u 117 1=word d (ren WordOp m) /\
 field u 118 1=word d (ren SrcImm m) /\ field u 119 1=word d (ren SrcPC m) /\
 field u 126 1=word d (enable m) /\ field u 158 7=word d (tag m).
Definition live prev st d m x y arg valid rs1 rs2 :=
 flag prev valid=true /\ forwarded (word prev arg) d m /\
 word prev rs1=x /\ word prev rs2=y /\ flag st 53563=false.
Lemma fields prev st d m x y arg valid rs1 rs2 c a : controls d m c a ->
 live prev st d m x y arg valid rs1 rs2 -> GprLastIssue.live prev st c a x y arg valid rs1 rs2.
Proof.
 intros (A & B & C & D & E & F & G & J) (V & K & W).
 unfold forwarded in K. rewrite A,B,C,D,E,F,G,J in K.
 destruct K as (U & P & Q & R & S & T & X & Y).
 exact (conj V (conj U (conj P (conj Q (conj R (conj S (conj T (conj X (conj Y W))))))))).
Qed.
Inductive launch (prev st:State) (d:State) (m:nat) (x y:Z) : Z -> Z -> Prop :=
| lane0 : live prev st d m x y 16304 52775 333944 332044 -> flag st 56672=false ->
  launch prev st d m x y 53201 53437
| lane1 : live prev st d m x y 16463 52811 333931 331948 -> flag st 56811=false ->
  launch prev st d m x y 53210 53440
| lane2 : live prev st d m x y 16623 52847 333694 331898 -> flag st 56756=false ->
  launch prev st d m x y 53218 53444
| lane3 : live prev st d m x y 16780 52884 333607 331843 -> flag st 56890=false ->
  launch prev st d m x y 53226 53447
| lane4 : live prev st d m x y 16937 52905 333542 331762 ->
  launch prev st d m x y 53232 53451
| lane5 : live prev st d m x y 17093 52926 333493 331706 ->
  launch prev st d m x y 53237 53454.
Lemma decode prev st d m x y p o c a : controls d m c a -> launch prev st d m x y p o ->
 GprLastIssue.launch prev st c a x y p o.
Proof.
 intros D L. destruct L.
 - apply GprLastIssue.lane0;[eapply fields;[exact D|eassumption]|assumption].
 - apply GprLastIssue.lane1;[eapply fields;[exact D|eassumption]|assumption].
 - apply GprLastIssue.lane2;[eapply fields;[exact D|eassumption]|assumption].
 - apply GprLastIssue.lane3;[eapply fields;[exact D|eassumption]|assumption].
 - apply GprLastIssue.lane4;[eapply fields;[exact D|eassumption]].
 - apply GprLastIssue.lane5;[eapply fields;[exact D|eassumption]].
Qed.
Definition issue (s:nat->IFF) k j t m w r :=
 let st:=fst (s (S k)) in
 launch (fst (s (Nat.pred j))) (fst (s j)) (fst (s (S t))) m
   (word st 215200) (word st 215215) (id (packet w)) (id (ArbExec.result r)).
Definition dispatch (s:nat->IFF) k i :=
  let prev:=fst (s k) in let n:=RobPhysical.index prev i in let a:=Prf.preg prev i in
  a<>0 /\ forall t m, allocated_lane s k n t m ->
  forall p, (S (S t)<=p<k)%nat -> clears s p n ->
  let st:=fst (s p) in
  (WbRobLoadFire.claims st n -> WbRobFall.int_hit st n) /\
  (forall w l r, In (w,(l,r)) mapping -> enabled st w=true -> rob_idx st w=Z.of_nat n ->
      issue s k p t m w r) /\
  forall j, (p<=j)%nat -> GprLast.last s a k j ->
    let next:=fst (s j) in
    lsu next a /\ forall w l r, In (w,(l,r)) mapping -> ArbResults.hit next a l r=true ->
      issue s k j t m w r.
Theorem on_trace start env s k n :
  DutTrace.legal start env s (S k) ->
  let prev:=fst (s k) in let st:=fst (s (S k)) in let i:=Slots.slot (env (S k)) in
  let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
  (67<=n<=70)%nat ->
  (Priority.event (env k) (env (S k)) prev i ->
    CsrIrq.arbitration prev st /\ LdEnable.trap prev=false /\ PhysicalChecker.matching prev st i /\
    exists c, ExAlu.encoding x c /\ (bitSlice x 7 12<>0 -> dispatch s k i)) ->
  PhysicalEvent.passes st n.
Proof.
  intros L prev st i x N P.
  refine (GprLastOp.on_trace _ _ _ _ _ L N _). intro E.
  destruct (P E) as (A & T & M & c & O & D).
  refine (conj A (conj T (conj M (ex_intro _ c (conj O _))))).
  intro Z. destruct (D Z) as [NZ Q]. split;[exact NZ|].
  intros t m Alloc p B W.
  pose proof (GprOpSource.allocated _ _ _ _ _ _ _ _ L E Alloc T O Z) as Ctrl.
  destruct (Q _ _ Alloc _ B W) as [G [Y V]].
  split;[exact G|]. split.
  - intros w l r I F J. exact (decode _ _ _ _ _ _ _ _ _ _ Ctrl (Y _ _ _ I F J)).
  - intros j J Last. destruct (V j J Last) as [U D0]. split;[exact U|].
    intros w l r I R. exact (decode _ _ _ _ _ _ _ _ _ _ Ctrl (D0 _ _ _ I R)).
Qed.
End GprOpIssue.
