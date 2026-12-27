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
From Huma Require Import HumaDutCsrPathClassRaw HumaDutCsrPathRequest.
From Huma Require Import HumaDutPipelineDut HumaDutPipelineRob HumaDutCsrPathMark HumaDutCsrPathMarkDecode.
Import PipelineDut.
From Huma Require Import HumaDutPipelineSeipRaw HumaDutPipelineSeipKnownBus.
From Huma Require Import HumaDutPipelineIllegalRaw HumaDutPipelineIllegalFlow.
From Huma Require Import HumaDutStqFastTypeRetire HumaDutGprPositive HumaDutLdEnable HumaDutPriority HumaDutRobDonePhysical.
From Huma Require Import HumaDutPipelineIllegalTrace HumaDutPipelineIllegalEdge HumaDutPipelineEncodingGap HumaDutFrontRetired HumaDutStqFastTypeQNoA HumaDutStqFastTypeQBOrigin HumaDutWbRobGeneration HumaDutStqFastTypeQRank HumaDutStqFastTypeQIssue HumaDutCsrPathIqAmoRaw HumaDutCsrPathIqAmoKind HumaDutPipelineClosure HumaDutCsrPathIqPaid HumaDutSharedIssue HumaDutNpcDeepJalIbAgeGeneration HumaDutNpcDeepLifeAllocate.
From Huma Require Import HumaDutCsrPathIqAmoAddr HumaDutStqFastTypeQOpClass HumaDutStqFastTypeQOpLink HumaDutStqFastTypeQOrigin HumaDutStq HumaDutGprOpPins.
From Huma Require Import HumaDutPipelineIrqAdmits HumaDutIrqExact HumaDutPipelineAccess HumaDutPipelineTrapEvent
 HumaDutPipelinePrivGap HumaDutPipelineReturnGap HumaDutPipelineSeipRoute HumaDutStqFastTypeStore
 HumaDutPipelineStable HumaDutPipelineFetchDirect HumaDutPipelineBranchLow HumaDutPipelineBranch
 HumaDutPipelineSv32Store HumaDutPipelineSv32Load HumaDutStqStaMode HumaDutStqProtocol HumaDutPipelineDataExact HumaDutPipelineDataEffective.
From Huma Require Import HumaDutPipelineMajorRaw.
Module PipelineMajorRetired.
Module Kd:=PipelineIllegalFlow.
Import GprPositiveFlow GprPositiveOp MatchPipe MatchDecodeBus MatchExtract GprOrigin GprOriginCert.
Module Fault := StqFastTypeFault.
Module Op:=GprOpFlow.

Section Atom.
Import WbRobMask GprPositivePins.
Lemma first_on d st i:observed d st -> (i<8)%nat ->
 let r:=port i in let q:=queue (GprPermitPins.port i) in
 StqFastTypeGate.code st q=47 -> pick st 5 (t q 43 38)<>2 ->
 flag st (id (first r))=true.
Proof.
 intros H I r q O N. pose proof (proj2 (wires _ I)) as A.
 pose proof (CsrPathIqAmoAddr.wiring _ I) as Side.
 pose proof (proj1 (GprPermitPins.each _ I)) as Q.
 unfold field in A. cbv zeta in A. rewrite !andb_true_iff in A.
 destruct A as [[[[[[[[[[[[_ X] _] _] _] C1] _] _] _] _] _] _] _].
 fold r q in X,C1,Side,Q. pose proof (opcode _ _ H _ Q _ _ X ltac:(lia)) as E.
 assert (Y:PhysicalGuard.read d st (id (side3 r)) true).
 { destruct (piece_value _ _ H _ Q 38 5 ltac:(lia) ltac:(lia) ltac:(lia)) as [M T].
   apply (compute _ _ H _ _ _ _ _ _ Side). unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold ev in T. rewrite T.
   set (n:=pick st 5 (t q 43 38)) in *.
   change (value 1 (Z.land ((Z.b2z (negb ((n mod 2^5) =? 2)) mod 2) mod 2) 1)=value 1 1).
   rewrite (Z.mod_small _ _ M),(proj2 (Z.eqb_neq _ _) N). reflexivity. }
 pose proof (pair_ok _ _ H _ _ _ _ _ C1 E Y) as F.
 rewrite (ReadRoute.bit_value _ _ _ _ F). change ((StqFastTypeGate.code st q=?47)&&true=true). rewrite O. reflexivity.
Qed.
Lemma atom_raw d st i:observed d st -> (i<8)%nat ->
 let x:=StqFastTypePins.port i in let q:=StqFastTypeTree.queue x in
 StqFastTypeGate.code st q=47 -> pick st 5 (t q 43 38)<>2 ->
 StqFastTypeEval.accepts st q=true ->
 StqWrite.cut (word st (GprOpFlow.raw GprOpFlow.Kind i)) 0 5=18 /\
 StqWrite.cut (StqWrite.cut (word st (GprOpFlow.raw GprOpFlow.Fn7 i)) 0 7) 2 5<>2.
Proof.
 intros H I x q C N F. pose proof (StqFastTypePins.each i I) as S.
 destruct S as (Q&_&A&_). fold x q in Q,A.
 assert (V:PhysicalGuard.read d st (id (StqFastTypeTree.valid x)) (StqFastTypeEval.accepts st q)).
 { destruct (good_tap d st H 1 (t q 43 10) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [K R].
   apply (compute _ _ H _ _ _ _ _ _ A). fold q.
   unfold ev,RV.resize,RV.cast,StqFastTypeEval.accepts in *. cbn [evalExpr sfbits]. rewrite R.
   destruct (bool1 _ K) as [b Z]. rewrite Z. destruct b;reflexivity. }
 rewrite F in V.
 destruct (CsrPathIqAmoRaw.ports _ I) as (D&X&R).
 destruct (CsrPathIqAmoKind.pins _ I) as [T M]. split.
 - rewrite <-R. refine (CsrPathIqAmoRaw.typed _ _ _ _ H (StqFastTypePins.each _ I) T M C _ V).
   apply (first_on _ _ _ H I);rewrite <-D;assumption.
 - destruct (GprOpPins.verified _ I) as (_&_&_&_&_&P).
   exact (CsrPathIqAmoRaw.func _ _ _ _ _ H Q P V N).
Qed.
End Atom.

(* The decoder classifies all funct5=2 atomics as LR, including reserved
   rs2 and funct3 combinations. Only the other atomics request an STQ slot. *)
Definition lr x:=x mod 128=47 /\ bitSlice x 27 32=2.
Definition safe x k f ty fn := f=0 -> k=0 -> PipelineEncodingGap.major x \/ lr x \/ (ty=18 /\ StqWrite.cut fn 2 5<>2).
(* A cleared latch has no decode source. At dispatch, the ROB offer
   supplies a real timestamp, so reset words never justify a retired row. *)
Definition valid o x k f ty fn := match o:option nat with Some _=>safe x k f ty fn | None=>True end.
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
  safe (fst (fst (queued st i))) (slice st (single (Kd.raw i)) 1) (slice st (Loc (queue_key i) 10) 1)
 (slice st (single (Op.raw Op.Kind i)) 5) (slice st (single (Op.raw Op.Fn7 i)) 7).
Proof.
 intros H I F A. destruct (GprLastNormal.ids _ I) as [Q P].
 set (r:=StqFastTypePins.port i) in *. set (q:=StqFastTypeTree.queue r) in *.
 change (StqWrite.cut (word st (Kd.raw i)) 0 1=0) in A.
 change (cut (word st (queue_key i)) 10 1=0) in F.
 change (fst (fst (queued st i))) with (cut (word st (queue_key i)) 11 32).
 unfold PipelineEncodingGap.major,lr. rewrite <-Q in F |- *.
 replace (cut (word st (id q)) 11 32 mod 128) with (StqFastTypeGate.code st q).
 2:{ symmetry. change (StqWrite.cut (word st (id q)) 11 32 mod 2^7=StqFastTypeGate.code st q).
   rewrite <- (StqWrite.cut_zero _ 7 ltac:(lia)).
   exact (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }
 destruct (in_dec Z.eq_dec (StqFastTypeGate.code st q) [3;15;19;23;35;51;55;99;103;111;115]) as [B|B];[left;exact B|].
 right. destruct (Z.eq_dec (StqFastTypeGate.code st q) 47) as [W|W].
 - assert (Y:bitSlice (cut (word st (id q)) 11 32) 27 32=pick st 5 (t q 43 38))
    by exact (nested _ 11 32 27 5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
   rewrite Y. destruct (Z.eq_dec (pick st 5 (t q 43 38)) 2) as [R|R];[left;auto|].
   right. apply (atom_raw _ _ _ H I W R). apply Z.eqb_eq. exact F.
 - assert (U:PhysicalGuard.read d st (Kd.raw i) true).
   { apply (PipelineMajorRaw.raw_type _ _ _ H I).
     + fold r q. change (~In (StqFastTypeGate.code st q) ([3;15;19;23;35;51;55;99;103;111;115]++[47])).
       intros G. apply in_app_or in G. destruct G as [G|[G|[]]];congruence.
     + apply Z.eqb_eq. exact F. }
 unfold StqWrite.cut,word in A. rewrite (proj2 (PhysicalGuard.field _ _ _ _ U)) in A. discriminate A.
Qed.
Lemma decoded_ok start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
  let st:=fst (s (S j)) in valid (MatchPipeEdge.decode_time env s (S j)) (fst (fst (decoded st i))) (Kd.db st i) (Fault.db st i) (Op.db Op.Kind st i) (Op.db Op.Fn7 st i).
Proof.
  intros L I. cbv zeta. pipeline_stage j L k Prev take_decode.

    rewrite (Kd.latchD _ _ _ _ _ L I),(Fault.latchD _ _ _ _ _ L I),
     (Op.latchD _ _ _ _ _ Op.Kind L I),(Op.latchD _ _ _ _ _ Op.Fn7 L I);
    pose proof (MatchPipeEdge.decode _ _ _ _ _ L I) as D;unfold MatchReplay.at_cycle in D;rewrite D.
  cbn [MatchPipeEdge.decode_time MatchPipeEdge.rename_time]. unfold MatchReplay.at_cycle. pipeline_cases Prev j Hold Logic.I.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H]. exact (raw_ok _ _ _ H I).
 - exact (Hold eq_refl).
Qed.
Lemma sent start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
  let z:=word (fst(s j)) (in_key i) in valid (MatchPipeEdge.rename_time env s (S j)) (GprOriginMatch.insn z) (cut z 7 1) (cut z 8 1)
   (Op.wb Op.Kind (fst(s j)) i) (Op.wb Op.Fn7 (fst(s j)) i).
Proof.
  intros L I. set (st:=fst (s j)).
  change (valid (MatchPipeEdge.rename_time env s (S j)) (fst (fst (MatchLatch.packet (word st (in_key i))))) (Kd.wb st i) (Fault.wb st i) (Op.wb Op.Kind st i) (Op.wb Op.Fn7 st i)).
  unfold st. clear st. pipeline_stage j L k Prev take_rename.
    rewrite (input_rename _ _ _ _ _ L I),(Kd.dispatch _ _ _ _ _ L I),(Fault.dispatch _ _ _ _ _ L I),
     (Op.dispatch _ _ _ _ _ Op.Kind L I),(Op.dispatch _ _ _ _ _ Op.Fn7 L I).
  cbn [MatchPipeEdge.decode_time MatchPipeEdge.rename_time]. unfold MatchReplay.at_cycle. pipeline_cases Prev j Hold Logic.I.
 - exact (decoded_ok _ _ _ _ _ L I).
 - specialize (Hold eq_refl).
    rewrite (Kd.latchR _ _ _ _ _ L I),(Fault.latchR _ _ _ _ _ L I),
     (Op.latchR _ _ _ _ _ Op.Kind L I),(Op.latchR _ _ _ _ _ Op.Fn7 L I).
    pose proof (MatchPipeEdge.rename _ _ _ _ _ L I) as A. unfold MatchReplay.at_cycle in A. rewrite A.
    exact Hold.
Qed.

Theorem retired init env s j i :
 DutTrace.legal init env s (S j) ->
 Priority.event (env j) (env (S j)) (fst(s j)) i ->
 StqFastTypeQNoA.rv32im s j ->
 LdEnable.trap (fst(s j))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s j i) in
 PipelineEncodingGap.major x \/ lr x.
Proof.
 intros L E N T x. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as [I _].
 pose proof (FrontRetired.history _ _ _ _ P N) as H.
 pose proof (RobHistory.event_source _ _ _ _ _ L E (SharedIssue.redirects _ _ _ _ P (or_intror H)) i ltac:(lia)) as S0.
 destruct (WbRobGeneration.source _ _ _ _ _ P S0) as (t&m&G).
 destruct (WbRobGeneration.held _ _ _ _ _ _ G) as (Jt&B&_).
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) P ltac:(lia)) as Lt.
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ Lt ltac:(lia) (proj1 (proj2 G))) as (a&X&_).
 pose proof (sent _ _ _ _ _ (DutEdge.previous _ _ _ _ Lt) (proj1 (proj1 (proj2 G)))) as U.
 rewrite X in U.
 assert (R: GprOrigin.source s j i=word (fst(s t)) (in_key m)).
 { refine (CsrPathIqPaid.replay _ _ _ _ _ t m P B (conj (proj1 (proj1 (WbRobGeneration.packet _ _ _ _ _ _ _ P G))) (proj2 G)) _).
   intros q Q. exact (NpcDeepLifeAllocate.enabled _ _ _ _
    (WbRobRetained.prefix _ _ _ _ q P ltac:(lia))
    (NpcDeepJalIbAgeGeneration.running _ _ _ _ _ (proj1 G) _ Q)). }
 pose proof (StqFastTypeRetire.clean _ _ _ _ _ L I E T) as C.
 pose proof (GprPositive.no_fault _ _ _ _ _ P I C) as F.
 pose proof (PipelineIllegalTrace.clean PipelineIllegalEdge.capture _ _ _ _ _ P I C) as A.
 unfold x. rewrite R in F,A |- *. specialize (U F A).
 destruct U as [U|[U|[K D]]];[left;exact U|right;exact U|].
 exfalso. pose proof (proj1 (proj2 G)) as V. pose proof (proj1 V) as M.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NoA. clear H G B R E.
 destruct (Frame.at_edge _ _ _ _ Lt) as [d H].
 assert (Ty:StqFastTypeQOrigin.kind (fst(s(S t))) m=18)
   by (rewrite (StqFastTypeQIssue.rename _ _ _ _ _ Lt M);exact K).
 refine (NoA (S t) m ltac:(lia) V _ Ty).
 rewrite (StqFastTypeQOpClass.request _ _ _ H V),Ty.
 assert (Y:StqFastTypeQOpLink.lane (fst(s(S t))) m=GprOpFlow.wb Op.Fn7 (fst(s t)) m).
 { destruct (DutEdge.at_edge _ _ _ _ Lt) as [z [G B]].
   destruct (GprOpFlow.layout Op.Fn7 m M) as (_&_&_&_&_&_&R).
   pose proof (Capture.capture _ _ _ G B _ _ _ R) as O.
   rewrite (proj1 (proj2 (StqFastTypeQOpClass.wiring _ _ M))).
   assert (E:Stq.id (StqFastTypeQOpClass.fieldpin m)=GprOpFlow.ren Op.Fn7 m) by (do 8 (destruct m;[reflexivity|]);lia).
   rewrite E. exact O. }
 rewrite Y,(proj2 (Z.eqb_neq _ _) D). reflexivity.
Qed.
Section Failure.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Definition gap:=LdEnable.trap old=false /\ lr x.
Lemma denied (G:gap):~CsrIrq.arbitration old st.
Proof.
 intro A. destruct G as (T&K&_).
 assert (M:~PipelineIrqAdmits.missed old) by exact
   (proj1 (PipelineIrqAdmits.exact _) (proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 A))).
 pose proof (proj1 (PipelineAccess.exact _ _ _ _ L E N T M) A) as P.
 unfold PipelineAccess.allowed in P. fold i x in P.
 destruct P as [_ [V|[[V _]|[[V _]|[[V _]|[[V _]|[V|[[V _]|[[V _]|[V _]]]]]]]]]].
 - pose proof (proj2 (proj2 (PipelineEncodingGap.outside_store _ V))) as W.
   unfold PipelineEncodingGap.major in W. rewrite K in W. cbn [In] in W. lia.
 - destruct (proj1 V) as [W|[W|W]];congruence.
 - apply StqFastTypeStore.store_opcode in V. congruence.
 - apply StqFastTypeStore.load_opcode in V. congruence.
 - rewrite (PipelineSeipRoute.opcode x ltac:(lia)) in V. discriminate.
 - lia.
 - pose proof (PipelinePrivGap.opcode x (or_intror V)). lia.
 - destruct V as [V|V];rewrite V in K;discriminate.
 - rewrite V in K;discriminate.
Qed.
Lemma unchecked (G:gap):~PhysicalChecker.checked st.
Proof.
 intro C. exact (denied G (proj1 (PipelineTrapEvent.arbitration _ _ _ _ L E)
    (conj (PipelineStable.checker_port st 25%nat C ltac:(lia))
          (PipelineStable.checker_port st 26%nat C ltac:(lia))))).
Qed.
Lemma failure (M:~PipelineIrqAdmits.missed old) (G:gap):~PhysicalEvent.passes st 25.
Proof. intro P. exact (denied G (proj2 (PipelineAccess.port _ _ _ _ L E M) P)). Qed.
Lemma major (T:LdEnable.trap old=false) (C:PhysicalChecker.checked st):
 PipelineEncodingGap.major x.
Proof.
 destruct (retired _ _ _ _ _ L E ltac:(intros u v B;apply N;lia) T) as [A|A].
 - exact A.
 - exact (False_rect _ (unchecked (conj T A) C)).
Qed.
Definition data:=if StqStaMode.direct old then True else
 ((StqProtocol.stores (LoadHistory.key x)=true -> PipelineSv32Store.permit old i=true) /\
 (LoadHistory.loads (LoadHistory.key x)=true -> PipelineSv32Load.permit old i=true)) /\
 (StqProtocol.stores (LoadHistory.key x)=true \/ LoadHistory.loads (LoadHistory.key x)=true ->
 PipelineDataExact.report old i (PipelineDataEffective.address env s j)).
Definition tail (base32:Prop):=
 if LdEnable.trap old then True else PipelineFetchDirect.fetch env s j /\
 (PipelineBranch.supported x -> ~base32 -> PipelineBranchLow.aligned env s j) /\ data.
Theorem exact base:PipelineEncodingGap.tail env s j base <-> ~gap /\ tail base.
Proof.
 unfold PipelineEncodingGap.tail,tail,gap. fold old i x.
 destruct (LdEnable.trap old) eqn:T;[intuition discriminate|].
 assert (U:PipelineEncodingGap.major x <-> ~lr x).
 { split.
   - intros W [K _]. unfold PipelineEncodingGap.major in W. rewrite K in W. cbn [In] in W. lia.
   - intro D. destruct (retired _ _ _ _ _ L E ltac:(intros u v B;apply N;lia) T) as [A|A];[exact A|contradiction]. }
 unfold PipelineEncodingGap.data,PipelineEncodingGap.operations,data. fold old i x.
 destruct (StqStaMode.direct old);rewrite U;tauto.
Qed.
End Failure.


End PipelineMajorRetired.
