From Coq Require Import Logic.Decidable.
From Huma Require Import HumaDutArithmeticRoute.
From Huma Require Import HumaDutStqDataVersion.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutCsrEvent.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutFrontRetired HumaDutFrontTranslation HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutStqFastTypeQNoA HumaDutIrqWinner.

From Huma Require Import HumaDutNormalBank HumaDutPipelineLoadReport HumaDutCsrPathExact.
From Huma Require Import HumaDutChecker HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutPipelineStoreReport HumaDutPipelineStorePorts
 HumaDutPipelineStoreWindow HumaDutPipelineSv32Store HumaDutPipelineFetchReport
 HumaDutStqProtocol HumaDutStqFastTypeStore HumaDutPipelineWidth HumaDutOrdinaryEntry
 HumaDutFrame HumaDutLoadCore HumaDutNpcFetch HumaDutEdgeRetire HumaDutLoadDecode HumaDutSequential
 HumaDutPipelinePassive HumaDutPipelineWalk HumaDutPipelineLoadHazard HumaDutPipelineLoadGuarded.
From Huma Require Import HumaDutPipelineStoreFault HumaDutPipelineDirect HumaDutFaultData
 HumaDutKnownMismatch HumaDutStqStaMode HumaDutPipelineStoreResidency.
From Huma Require Import HumaDutPipelineDualIssue HumaDutPipelineDualInteger
 HumaDutGprPositiveLookup HumaDutPipelineArithmetic HumaDutArithmetic
 HumaDutPipelinePageReport HumaDutPipelineIntegerReport HumaDutPipelineRetry.
From Huma Require Import HumaDutPipelineDualChecker HumaDutPipelineDualWitness
 HumaDutPipelineGprReverse HumaDutGprData HumaDutPipelineWalkContract
 HumaDutPipelineZicsrWalk HumaDutWalkNextMode HumaDutCsrIrq HumaDutLdEnable
 HumaDutPipelineStable HumaDutPipelineRetirement.
From Huma Require Import HumaDutGprCommit HumaDutGprPositive HumaDutGprPositiveAddress
 HumaDutStqFastTypeRetire HumaDutResultRd HumaDutUValue HumaDutExLoadReplay
 HumaDutCapture HumaDutCapture0 HumaDutPc HumaDutSlotsBank0.
Import Capture PhysicalPc.
From Huma Require Import HumaDutPipelineIntegerWalk HumaDutPipelineRegular
 HumaDutPipelineTrapEvent HumaDutPipelineIrqAdmits HumaDutIrqExact HumaDutStqFastTypeStore.
From Huma Require Import HumaDutPipelineIntegerBundle HumaDutPipelineFiltered HumaDutPipelineAluConstant
 HumaDutPipelineAluReplay HumaDutPipelineAluEffect HumaDutExAlu HumaDutPrf HumaDutPipelineSymmetry
 HumaDutPipelineRegisterReference HumaDutPipelineIntegerBefore HumaDutPipelineDualWitness.
From Huma Require Import HumaDutPipelineExtraReplay HumaDutPipelineOperands
 HumaDutPipelineImmediateEval HumaDutPipelineImmediateOp HumaDutCompareExecution HumaDutShiftExecution
 HumaDutExCompare HumaDutCompareReg HumaDutShiftLookup HumaDutShiftRef HumaDutStatusBits HumaDutSeqCompare.
From Huma Require Import HumaDutArbReplay HumaDutLogicProducer HumaDutLogicExecution HumaDutCompareImm
 HumaDutNpcNextIndirect HumaDutPipelineImmediateTrace HumaDutMoveRoute HumaDutArbBus.
From Huma Require Import HumaDutNpcDeepLdIqNetworks HumaDutPipelineIntegerConflict HumaDutPipelineDualInteger HumaDutPipelineDirect.
From Huma Require Import HumaDutWbRob HumaDutWbRobRetained HumaDutWbRobNonzero HumaDutWbRobPacket
 HumaDutWbRobCommit HumaDutLoadCore HumaDutReadZero.
From Huma Require Import HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu
 HumaDutReadZero HumaDutPipelineDelivery HumaDutCsrPathRowIssue HumaDutGprIqLayout
 HumaDutRobDonePort.
From Huma Require Import HumaDutGprLastOp HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprIqGrant HumaDutGprIqHistory HumaDutWbRobOwned HumaDutWbRobOrigin
 HumaDutGprOrigin HumaDutStqWrite HumaDutBus HumaDutLdEnable.
From Huma Require Import HumaDutNpcDeepLdIqTicket HumaDutNpcDeepLdIqSplit
 HumaDutStqFastTypeQBHeldCover HumaDutArbExec.

From Huma Require Import HumaDutNpcDeepLdIqFeed HumaDutPipelineRecovery HumaDutGprIqDispatch.

From Huma Require Import HumaDutMoveRoute HumaDutPipelineImmediateDrive
 HumaDutPipelineImmediateTrace HumaDutPipelineImmediatePacket HumaDutPipelineImmediateLatch
 HumaDutPipelineImmediateSource HumaDutPipelineImmediateAlu HumaDutCsrPathIq
 HumaDutPipelineImmediateOrdinary.
From Huma Require Import HumaDutPipelineImmediateOp HumaDutPipelineImmediateEval.
From Huma Require Import HumaDutWbRobOrdinary HumaDutGprLastOp HumaDutStatusBits.
From Huma Require Import HumaDutNpcDeepLdIqFeed.
From Huma Require Import HumaDutWbRobTransition HumaDutPipelineFlexible HumaDutPipelineResult
 HumaDutUpperExecution HumaDutShiftProducer HumaDutAddProducer HumaDutStqDataVersion
 HumaDutPipelineDivide HumaDutExMulLookup HumaDutArithmeticRoute.
From Huma Require Import HumaDutRobDonePhysical HumaDutPipelineArithmetic HumaDutArithmetic.
From Huma Require Import HumaDutPipelineProductStall HumaDutPipelineProductReplay.
From Huma Require Import HumaDutWbRobExecution HumaDutStqFastTypeQBHeldOneIssue
 HumaDutNpcDeepLdIqLong HumaDutStqFastTypeQBHeldMaskPort HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutPipelineDualDecide HumaDutPipelineWakeFind
 HumaDutStqFastTypeQBHeldLong HumaDutStqFastTypeQBHeldSlow HumaDutWbRobEdge.
From Huma Require Import HumaDutNpcDeepLdIqNetworks HumaDutPipelineIntegerConflict HumaDutPipelineDualRead HumaDutPipelineStoreBoth HumaDutPipelineIqRead HumaDutPipelineOperandGrant HumaDutPipelineRegisterReference.
From Huma Require Import HumaMul HumaDiv HumaDivControl HumaDutPipelineDivideDrive HumaDutExDiv.
Module PipelineIntegerGrant.
Import PipelineDualDecide PipelineWakeFind.
Lemma interval_dec a p (P:nat->Prop):
 (forall q,test (P q)) -> test (forall q,(a<=q<p)%nat -> P q).
Proof.
 intro D. destruct (some_test p (fun q=>(a<=q)%nat /\ ~P q)
   (fun q=>and_test (a<=q)%nat (~P q) ltac:(unfold test;lia) ltac:(unfold test;destruct (D q);tauto))) as [(q&Q&R&H)|No].
 - right. intro V. apply H. apply V. lia.
 - left. intros q Q. destruct (D q) as [H|H];[exact H|].
   exfalso. apply No. exists q. split;[lia|split;[lia|exact H]].
Qed.
Lemma long_dec s p u q:test (NpcDeepLdIqLong.chrono s p u q).
Proof.
 unfold NpcDeepLdIqLong.chrono,NpcDeepLdIqLong.front.
 apply and_test;[apply flag_test|]. apply and_test.
 - apply (bounded p);[intros v [B _];lia|intro v].
   apply and_test;[unfold test;lia|]. apply and_test.
   + unfold StqFastTypeQBHeldMaskPort.stage. apply and_test;[apply flag_test|].
     apply and_test;[apply interval_dec;intro;apply and_test|];apply flag_test.
   + destruct u as [|[|[|[|u]]]];try (unfold test;lia);
       unfold NpcDeepLdIqLong.admitted;apply and_test;first [apply flag_test|apply interval_dec;intro;apply flag_test].
 - destruct u as [|[|[|[|u]]]];try (unfold test;lia);apply interval_dec;intro;apply flag_test.
Qed.
Import Frame Bus WbRob WbRobRetained WbRobNonzero LoadLogic ReadZero StqFastTypeQBHeldSelectAlu
 WbRobTransition PipelineImmediateEval PipelineImmediateTrace.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let n:=RobPhysical.index old i.
Let src b:=StqDataVersion.fetch s (PipelineRegisterReference.version old j i x b).
Definition origin p u q:=
 if (x mod 128=?51) && (bitSlice x 25 32=?1)
 then PipelineProductStall.prior s p n u q
 else StqFastTypeQBHeldRelay.prior s p n u q.
Definition grant a b:=exists t m p u q,
 allocated_lane s j n t m /\ (S(S t)<=p<j)%nat /\ clears s p n /\
 (u<6)%nat /\ enabled (fst(s p)) (win u)=true /\ rob_idx (fst(s p)) (win u)=Z.of_nat n /\
 origin p u q /\ GprIqGrant.route s t m q (GprIqLayout.arg u) /\
 a=NpcDeepLdIqFeed.src1 (fst(s q)) u /\ b=NpcDeepLdIqFeed.src2 (fst(s q)) u.
Definition check:=exists a b r,grant a b /\ PipelineIntegerBefore.eval x a b r /\
 PipelineIntegerBefore.eval x (src false) (src true) r.
Lemma origin_dec p u q:test (origin p u q).
Proof.
 unfold origin. destruct (_ && _).
 - unfold PipelineProductStall.prior,StqFastTypeQBHeldLong.start. apply and_test.
   + repeat first [apply and_test|apply flag_test|apply interval_dec;intro;apply flag_test];unfold test;lia.
   + apply and_test;[|apply long_dec]. unfold StqFastTypeQBHeldSlow.slow.
     destruct u as [|[|[|[|u]]]];try apply flag_test;unfold test;tauto.
 - unfold StqFastTypeQBHeldRelay.prior.
   repeat first [apply and_test|apply flag_test|apply interval_dec;intro;repeat first [apply and_test|apply flag_test]];unfold test;lia.
Qed.
Lemma grant_dec:test (exists a b,grant a b).
Proof.
 set (P:=fun t m p u q=>allocated_lane s j n t m /\ (S(S t)<=p<j)%nat /\ clears s p n /\
   (u<6)%nat /\ enabled (fst(s p)) (win u)=true /\ rob_idx (fst(s p)) (win u)=Z.of_nat n /\
   origin p u q /\ GprIqGrant.route s t m q (GprIqLayout.arg u)).
 assert (Dec:test (exists t m p u q,P t m p u q)).
 { unfold P. apply (bounded j);[intros t (m&p&u&q&_&B&_);lia|intro t].
   apply (bounded 8%nat);[intros m (p&u&q&[_ [[M _] _]]&_);exact M|intro m].
   apply (bounded j);[intros p (u&q&_&B&_);lia|intro p].
   apply (bounded 6%nat);[intros u (q&_&_&_&B&_);exact B|intro u].
   apply (bounded p).
   - intros q (_&_&_&_&_&_&Q&_). unfold origin in Q.
     destruct (_ && _) in Q;[exact (proj2 (proj1 (proj1 Q)))|exact (proj2 (proj1 Q))].
   - intro q. unfold clears,waiting,WbRobEdge.ready.
     repeat first [apply allocation|apply origin_dec|apply PipelineDualDecide.route|apply flag_test|apply and_test];unfold test;lia. }
 destruct Dec as [(t&m&p&u&q&A&B&C&D&E&F&G&H)|No].
 - left. eexists _,_. exists t,m,p,u,q. exact (conj A (conj B (conj C (conj D (conj E (conj F (conj G (conj H (conj eq_refl eq_refl))))))))).
 - right. intros (a&b&t&m&p&u&q&A&B&C&D&E&F&G&H&_). apply No. exists t,m,p,u,q.
   exact (conj A (conj B (conj C (conj D (conj E (conj F (conj G H))))))).
Qed.
Lemma short p u q:
 (x mod 128=19 \/ x mod 128=51 /\ bitSlice x 25 32<>1) ->
 StqFastTypeQBHeldRelay.prior s p n u q -> origin p u q.
Proof.
 unfold origin. intros [O|[O F]];rewrite O;[auto|rewrite (proj2 (Z.eqb_neq _ _) F);auto].
Qed.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis K:GprPositiveLookup.encoding x.
Hypothesis T:LdEnable.trap old=false.
Hypothesis A:CsrIrq.arbitration old st.
Let I:=proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 A).
Let F:=PipelineIntegerBundle.quiet _ _ _ _ L E N0 K T.
Let Y:=proj1 (PipelineFetchReport.integer25 _ _ _ _ L E N F I K)
 (proj1 (proj2 (PipelineTrapEvent.arbitration _ _ _ _ L E) A)).
Hypothesis NF:~PipelineDirect.free s j i x.
Let NZ:bitSlice x 7 12<>0:=fun Z=>NF (or_introl Z).
Let D:PipelineArithmetic.decoded env s j:=conj (PipelineFetchReport.integer_clear _ _ _ _ L E N F I K Y) K.
Lemma no_move:x mod 128=19 -> MoveRoute.marker s j i<>1.
Proof.
 intros O M. pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W.
 pose proof (proj2 (proj2 (MoveRoute.shape _ _ _ _ L E (PipelineArithmetic.normal_clear _ _ _ _ L N E D)
   ltac:(fold i;now rewrite <-W) M))) as Z. fold i in Z. rewrite <-W in Z.
 apply NF. right. split;[intro;right;auto|intro;lia].
Qed.
Lemma tag:Prf.preg old i<>0.
Proof.
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W.
 apply (PipelineArithmetic.allocated_clear _ _ _ _ L N E D);fold i;rewrite <-W;[exact NZ|].
 intro R. apply no_move. pose proof (ArithmeticRoute.total _ K) as Enc. rewrite R in Enc. exact (proj1 Enc).
Qed.
Lemma replay op y:
 (x mod 128=19 /\ immediate op=true \/ x mod 128=51 /\ bitSlice x 25 32<>1 /\ immediate op=false) ->
 bitSlice x 12 15=func op -> top op (bitSlice x 25 32) ->
 (forall d v a b z,observed d v -> Bus.routed d v -> grant a b ->
 PipelineImmediateOp.execution op v false a (if immediate op then imm x else b) z -> word v z=y) ->
 ArbReplay.read s j i=y.
Proof.
 intros Mode Fn Hi Exec.
 assert (Pc:pc x=false) by (unfold pc;destruct Mode as [[O _]|[O _]];now rewrite O).
 assert (Bit:imm_bit x=immediate op) by (unfold imm_bit;destruct Mode as [[O B]|[O [_ B]]];now rewrite O,B).
 assert (Match:PipelineImmediateOp.matches op x) by (unfold PipelineImmediateOp.matches,fn;destruct Mode as [[O _]|[O _]];rewrite O;exact Fn).
 set (rel:=fun a z=>exists b,grant a b /\ z=(if immediate op then imm x else b)).
 assert (Ord:forall t m,allocated_lane s j n t m -> WbRobOrdinary.ordinary s t m).
 { intros t m Alloc. destruct Mode as [[O _]|[O _]].
   - exact (PipelineImmediateOrdinary.ordinary _ _ _ _ _ _ _ L E Alloc T (or_introl O) (fun _=>no_move O)).
   - exact (GprLastOp.ordinary _ _ _ _ _ _ _ L E Alloc O). }
 refine (PipelineExtraReplay.merge _ _ _ _ _ _ (fun v z=>exists a b,rel a b /\ PipelineImmediateOp.execution op v false a b z)
   L E T tag (PipelineResult.run _ _ _ _ _ _ L E N tag Ord _) _).
 - intros t m Alloc p P C.
   assert (Op:arithmetic x) by (destruct Mode as [[O _]|[O [H _]]];[left;left|right];auto).
   pose proof (PipelineImmediateSource.allocated _ _ _ _ _ _ _ L E Alloc T Op NZ) as Full.
   pose proof (proj1 Full) as Ctrl. fold x in Ctrl. rewrite Pc in Ctrl.
   refine (PipelineFlexible.forward init env s j i t m p rel op x false L E N Bit Match Hi
     (fun _=>eq_refl) (Ord _ _ Alloc) Ctrl Alloc P _ eq_refl _).
   + intros u U En Id q Q G. exists (NpcDeepLdIqFeed.src2 (fst(s q)) u). split;[|reflexivity].
     exists t,m,p,u,q. apply (short p u q) in Q;[|destruct Mode as [[O _]|[O [H _]]];auto].
     exact (conj Alloc (conj P (conj C (conj U (conj En (conj Id (conj Q (conj G (conj eq_refl eq_refl))))))))).
   + intro Imm. split;[exact Full|]. left. destruct Mode as [[O _]|[_ [_ V]]];congruence.
 - intros d v z H R (a&b&[r [G ->]]&X). exact (Exec _ _ _ _ _ H R G X).
Qed.
Lemma literal:x mod 128=19 -> imm x=NpcNextIndirect.immediate x.
Proof.
 intro O. unfold imm. rewrite O. apply Z.mod_small. exact (ArbBus.range _ _ 20 12 ltac:(lia) ltac:(lia)).
Qed.
Lemma long_result mode y:
 PipelineProductStall.matches x mode ->
 (forall a b,grant a b -> PipelineProductStall.expected x mode a b=y) ->
 ArbReplay.read s j i=y.
Proof.
 intros Enc Same. destruct (PipelineProductStall.arithmetic _ _ Enc) as [O Fn].
 refine (PipelineProductReplay.result_at _ _ _ _ _ _ L E (proj1 (proj1 (orb_false_iff _ _) T))
    (PipelineResult.run _ _ _ _ _ (fun d z=>word d z=y) L E N tag (fun t m B=>GprLastOp.ordinary _ _ _ _ _ _ _ L E B O) _)).
 intros t m B p P Cl.
 refine (PipelineProductStall.route_value _ _ _ _ _ _ _ _ mode y L E N T Enc NZ B P _).
 intros u U En Id q Q G. apply Same. exists t,m,p,u,q.
 assert (Z:origin p u q) by (unfold origin;rewrite O,Fn;exact Q).
 exact (conj B (conj P (conj Cl (conj U (conj En (conj Id (conj Z (conj G (conj eq_refl eq_refl))))))))).
Qed.
Import PipelineIntegerBefore.
Lemma opcodes:x mod 128=51 \/ x mod 128=19.
Proof.
 destruct (Z.eq_dec (x mod 128) 51);[now left|].
 destruct (Z.eq_dec (x mod 128) 19);[now right|].
 exfalso. apply NF. right. split;intro U;contradiction.
Qed.
Lemma last_true (f:nat->bool) p q r:
 (q<p)%nat -> (r<p)%nat -> f q=true -> f r=true ->
 (forall h,(q<h<p)%nat -> f h=false) ->
 (forall h,(r<h<p)%nat -> f h=false) -> q=r.
Proof.
 intros Q R X Y0 U V. destruct (Nat.lt_trichotomy q r) as [B|[B|B]];
 [specialize (U r ltac:(lia))| |specialize (V q ltac:(lia))];congruence.
Qed.
Lemma origin_unique p u q r:origin p u q -> origin p u r -> q=r.
Proof.
 unfold origin. destruct (_ && _).
 - intros (_&_&_&(v&Q&[F0 [H _]]&V)&Time) (_&_&_&(w&R&[G [J _]]&W)&Time2).
   assert (Eq:v=w \/ q=r).
   { destruct u as [|[|[|[|u]]]];cbn in V,W,Time,Time2;try contradiction.
     2,4:destruct V as [X D0];destruct W as [Y0 B];left;
       destruct (Nat.lt_trichotomy v w) as [Z|[Z|Z]];
         [specialize (D0 w ltac:(lia))| |specialize (B v ltac:(lia))];congruence.
     all: right;congruence. }
   destruct Eq as [->|Eq];[|exact Eq].
   exact (last_true (fun h=>flag (fst(s h)) (StqFastTypeQBHeldMaskPort.fire u)) w q r
     (proj1 Q) (proj1 R) F0 G (fun h B=>proj1 (H h B)) (fun h B=>proj1 (J h B))).
 - intros (Q&_&_&F0&H&_) (R&_&_&G&J&_).
   exact (last_true (fun h=>flag (fst(s h)) (StqFastTypeQBHeldSelectAlu.fire u)) p q r
     (proj2 Q) (proj2 R) F0 G (fun h B=>proj1 (H h B)) (fun h B=>proj1 (J h B))).
Qed.
Lemma unique a b c d:grant a b -> grant c d -> a=c /\ b=d.
Proof.
 intros (t&m&p&u&q&Alloc&P&Cl&U&En&Id&Q&_&->&->)
   (t'&m'&p'&v&r&Alloc'&P'&Cl'&V&En'&Id'&R&_&->&->).
 pose proof (DutEdge.previous _ _ _ _ L) as Prev.
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ Prev Alloc Alloc') as [<- <-].
 assert (Ord:WbRobOrdinary.ordinary s t m).
 { destruct opcodes as [O|O].
   - exact (GprLastOp.ordinary _ _ _ _ _ _ _ L E Alloc O).
   - exact (PipelineImmediateOrdinary.ordinary _ _ _ _ _ _ _ L E Alloc T (or_introl O) (fun _=>no_move O)). }
 destruct (WbRobExecution.once _ _ _ _ _ _ _ L E (proj1 (proj1 (orb_false_iff _ _) T)) tag Alloc
   (WbRobOrdinary.mask _ _ _ _ _ _ _ Prev Alloc Ord)) as (z&_&_&_&Once).
 pose proof (Once p P Cl) as Eq. pose proof (Once p' P' Cl') as Eq'. subst p p'.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ Prev N) as Plain.
 destruct (PipelineRecovery.ticket _ _ _ _ Prev Plain) as [Launch Guard].
 pose proof (StqFastTypeQBHeldCover.maintained NpcDeepLdIqTicket.circuit init env s j Prev Plain
   (FrontRetired.pending _ _ _ _ Prev Plain) Launch Guard) as History.
 assert (Range:(n<128)%nat) by (destruct (RobPhysical.event _ _ _ _ _ L E) as (B&W&_);exact (proj1(RobPort.coordinates _ _ W B))).
 destruct (History z n u ltac:(lia) Range U En Id) as (h&_&_&_&_&A1).
 destruct (History z n v ltac:(lia) Range V En' Id') as (g&_&_&_&_&A2).
 destruct (StqFastTypeQBHeldOneIssue.unique _ _ _ _ _ _ _ _ _
   (prefix _ _ _ _ z Prev ltac:(lia)) Range A1 A2) as [_ <-].
 destruct (origin_unique _ _ _ _ Q R). split;reflexivity.
Qed.
Lemma replay_value a0 b0 z0 y:eval x a0 b0 z0 ->
 (forall a b r,grant a b -> eval x a b r -> (a=a0 -> b=b0 -> r=z0) -> r=y) ->
 ArbReplay.read s j i=y.
Proof.
 intros Ref Same.
 destruct Ref as [c C|c C|c C|c C|C|C|c C|c C|c C].
 - refine (PipelineProductReplay.result_at _ _ _ _ _ _ L E (proj1 (proj1 (orb_false_iff _ _) T))
    (PipelineResult.run _ _ _ _ _ (fun d z=>word d z=y) L E N tag (fun t m B=>GprLastOp.ordinary _ _ _ _ _ _ _ L E B (proj1 C)) _)).
   intros t m B p P0 Cl.
   refine (PipelineAluEffect.produces _ _ _ _ _ c _ _ _ y L E N T C NZ B P0 _).
   intros u U En Id q Q G.
   refine (Same _ _ _ _ (basic _ _ _ c C) _).
   2:{ intros -> ->. reflexivity. }
   assert (Alt:bitSlice x 25 32<>1) by (rewrite (proj2 (proj2 C));destruct c;discriminate).
   apply (short p u q (or_intror (conj (proj1 C) Alt))) in Q.
   exists t,m,p,u,q. exact (conj B (conj P0 (conj Cl (conj U (conj En (conj Id (conj Q (conj G (conj eq_refl eq_refl))))))))).
 - destruct C as [O [Fn Hi]]. assert (Alt:bitSlice x 25 32<>1) by lia. refine (replay (RegCmp c) _ (or_intror (conj O (conj Alt eq_refl))) Fn Hi _).
   intros d v a b z H R G X. rewrite (CompareExecution.result _ _ c _ _ _ H R X).
   refine (Same _ _ _ G (compare _ _ _ c (conj O (conj Fn Hi))) _);intros -> ->;reflexivity.
 - destruct C as [O [Fn Hi]].
   assert (Alt:bitSlice x 25 32<>1) by (rewrite Hi;destruct c;discriminate).
   refine (replay (RegShift c) _ (or_intror (conj O (conj Alt eq_refl))) Fn Hi _).
   intros d v a b z H R G X. rewrite (ShiftExecution.result _ _ c _ _ _ H R X).
   refine (Same _ _ _ G (shift _ _ _ c (conj O (conj Fn Hi))) _);intros -> ->;reflexivity.
 - apply (long_result (PipelineProductStall.Multiply c) _ C).
   intros a b G. refine (Same _ _ _ G (mul _ _ _ c C) _);intros -> ->;reflexivity.
 - apply (long_result PipelineProductStall.Divide _ C).
   intros a b G. refine (Same _ _ _ G (divrem _ _ _ C) _);intros -> ->;reflexivity.
 - destruct C as [O Fn]. refine (replay Plus _ (or_introl (conj O eq_refl)) Fn Logic.I _).
   intros d v a b z H R G X. cbn [immediate] in X. rewrite (literal O) in X.
   rewrite (UpperExecution.result _ _ _ _ _ _ H R X).
   refine (Same _ _ _ G (addi _ _ _ (conj O Fn)) _);intros -> ->;reflexivity.
 - destruct C as [O [Fn Logic0]]. destruct c;try discriminate;
   [refine (replay Conj _ (or_introl (conj O eq_refl)) Fn Logic.I _)|
    refine (replay Disj _ (or_introl (conj O eq_refl)) Fn Logic.I _)|
    refine (replay Xor _ (or_introl (conj O eq_refl)) Fn Logic.I _)];
   intros d v a b z H R G X;cbn [immediate] in X;rewrite (literal O) in X;
   rewrite (LogicExecution.result _ _ _ _ _ _ H R Logic0 X);
   refine (Same _ _ _ G (logici _ _ _ _ (conj O (conj Fn Logic0))) _);intros -> ->;reflexivity.
 - destruct C as [O Fn]. destruct c;
   [refine (replay Signed _ (or_introl (conj O eq_refl)) Fn Logic.I _)|
    refine (replay Unsigned _ (or_introl (conj O eq_refl)) Fn Logic.I _)];
   intros d v a b z H R G X;cbn [immediate] in X;rewrite (literal O) in X.
   + rewrite (CompareExecution.result _ _ true _ _ _ H R X). refine (Same _ _ _ G (cmpi _ _ _ true (conj O Fn)) _);intros -> ->;reflexivity.
   + rewrite (CompareExecution.result _ _ false _ _ _ H R X). refine (Same _ _ _ G (cmpi _ _ _ false (conj O Fn)) _);intros -> ->;reflexivity.
 - destruct C as [O [Fn Hi]]. refine (replay (Shift c) _ (or_introl (conj O eq_refl)) Fn Hi _).
   intros d v a b z H R G X. cbn [immediate] in X. rewrite (literal O) in X.
   rewrite (ShiftExecution.result _ _ c _ _ _ H R X).
   change (StatusBits.field _ 0 5) with (bitSlice (NpcNextIndirect.immediate x) 0 5).
   rewrite ShiftProducer.low. refine (Same _ _ _ G (shifti _ _ _ c (conj O (conj Fn Hi))) _);intros -> ->;reflexivity.
Qed.
Lemma exists_grant:exists a b,grant a b.
Proof.
 destruct grant_dec as [G|No];[exact G|].
 destruct (total x (src false) (src true) K opcodes) as [y Ref].
 assert (Any:forall z,ArbReplay.read s j i=z).
 { intro z. apply (replay_value _ _ _ _ Ref). intros a b r G. exfalso. apply No. now exists a,b. }
 discriminate (eq_trans (eq_sym (Any 0)) (Any 1)).
Qed.
Lemma actual a b r:grant a b -> eval x a b r -> ArbReplay.read s j i=r.
Proof.
 intros G R. apply (replay_value a b r r R).
 intros c d z H _ Eq. destruct (unique _ _ _ _ H G). auto.
Qed.
Theorem exact:PipelineIntegerBefore.writeback env s j <-> check.
Proof.
 unfold PipelineIntegerBefore.writeback. fold i old x.
 rewrite <-(ExLoadReplay.on_trace _ _ _ _ _ (DutEdge.previous _ _ _ _ L)).
 split.
 - intro W. destruct exists_grant as (a&b&G). destruct (total x a b K opcodes) as [r R].
   exists a,b,r. rewrite (actual a b r G R) in W. exact (conj G (conj R W)).
 - intros (a&b&r&G&R&V). rewrite (actual a b r G R). exact V.
Qed.
Definition touched t q:=exists b h d z,
 (x mod 128=51 \/ x mod 128=19 /\ b=false) /\
 (let v:=PipelineRegisterReference.version old j i x b in 0<snd v<128 /\
 (h<q /\ z<18)%nat /\ pulse s t (snd v) h d z /\
 (17<=stamp h z)%nat /\ conflict (fst(s(stamp h z))) d /\
 NpcDeepLdIqNetworks.read (fst(s q)) (snd v)<>StqDataVersion.fetch s v).
Lemma touched_dec t q:test (touched t q).
Proof.
 unfold touched;cbv zeta. apply either. intro b.
 apply (bounded q);[intros h (d&z&_&_&[P _]&_);exact P|intro h].
 apply (bounded 128%nat);[intros d (z&_&_&_&(_&_&_&_&[[[[B _] _] _] _]&_)&_);exact B|intro d].
 apply (bounded 18%nat);[intros z (_&_&[_ Z]&_);exact Z|intro z].
 apply and_test.
 - unfold test. destruct b;[intuition (discriminate || lia)|intuition lia].
 - apply and_test;[unfold test;lia|]. apply and_test;[unfold test;lia|].
   apply and_test;[apply memory|]. apply and_test;[unfold test;lia|].
   apply and_test;[apply PipelineDualDecide.check|unfold test;lia].
Qed.
Definition active:=exists t m p u q,
 allocated_lane s j n t m /\ (S(S t)<=p<j)%nat /\ clears s p n /\
 (u<6)%nat /\ enabled (fst(s p)) (win u)=true /\ rob_idx (fst(s p)) (win u)=Z.of_nat n /\
 origin p u q /\ GprIqGrant.route s t m q (GprIqLayout.arg u) /\ touched t q.
Lemma age p u q:origin p u q -> (0<q<p)%nat.
Proof. unfold origin. destruct (_ && _);intro H;[exact (proj1 (proj1 H))|exact (proj1 H)]. Qed.
Lemma broad:active -> PipelineIntegerConflict.collision s j i.
Proof.
 intros (t&m&p&u&q&B&P&_&U&_&_&Q&G&b&h&d&z&H).
 pose proof (age _ _ _ Q). exists t,m,u,q,b,h,d,z.
 assert (J:(S q<j)%nat) by lia. exact (conj B (conj (conj U J) (conj G H))).
Qed.
Let Normal:=PipelineArithmetic.normal_clear _ _ _ _ L N E D.
Lemma clean t m u q b:
 allocated_lane s j n t m -> (u<6 /\ S q<j)%nat -> GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 ~touched t q -> (x mod 128=51 \/ x mod 128=19 /\ b=false) ->
 let v:=PipelineRegisterReference.version old j i x b in 0<snd v<128 ->
 NpcDeepLdIqNetworks.read (fst(s q)) (snd v)=StqDataVersion.fetch s v.
Proof.
 intros B U G No O v V.
 destruct (Z.eq_dec (NpcDeepLdIqNetworks.read (fst(s q)) (snd v)) (StqDataVersion.fetch s v)) as [Eq|Diff];[exact Eq|].
 refine (PipelineDualRead.read _ _ _ _ _ t m u q b L E N (proj1 Normal) O
    (StqFastTypeQNoA.plain _ _ _ _ L N0) B U G V _).
 intros h d z P W. apply (PipelineStoreBoth.resolve _ _ _ _ L N0).
 - unfold stamp. destruct (z<?4)%nat;lia.
 - intro J. right. intros a R X Z H C. apply No. exists b,h,d,z.
   exact (conj O (conj V (conj P (conj W (conj J (conj (ex_intro _ a (conj R (conj X (conj Z (conj H C))))) Diff)))))).
Qed.
Lemma immediate_unused a b c r:x mod 128=19 -> eval x a b r -> eval x a c r.
Proof.
 intros O H. destruct H as [d R|d R|d R|d R|R|R|d R|d R|d R].
 1-5:pose proof (proj1 R) as Op;change (x mod 128=51) in Op;lia.
 - exact (addi _ _ _ R).
 - exact (logici _ _ _ d R).
 - exact (cmpi _ _ _ d R).
 - exact (shifti _ _ _ d R).
Qed.
Theorem narrow:active \/ check.
Proof.
 destruct exists_grant as (a&b&H). pose proof H as Grant.
 destruct H as (t&m&p&u&q&B&P&Cl&U&En&Id&Q&G&Ha&Hb).
 destruct (touched_dec t q) as [Hit|No].
 - left. exists t,m,p,u,q. exact (conj B (conj P (conj Cl (conj U (conj En (conj Id (conj Q (conj G Hit)))))))).
 - right. destruct (total x a b K opcodes) as [r R].
   exists a,b,r. split;[exact Grant|]. split;[exact R|].
   pose proof (age _ _ _ Q) as Age.
   destruct opcodes as [O|O].
   + set (prior:=fun (_:nat->IFF) (h _:nat) (_ v:nat)=>v=q /\ (0<v<h)%nat).
     assert (Read:PipelineIqRead.available prior s j i x).
     { intros t' m' B' p' P' _ u' U' _ _ q' [-> J] G' b' v V.
       destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) B B') as [<- <-].
       exact (clean t m u' q b' B ltac:(lia) G' No (or_introl O) V). }
     destruct (PipelineIqRead.issued prior (fun _ _ _ _ _ Z=>proj2 Z) _ _ _ _ L E N Normal O Read
       t m B p P Cl u U En Id q (conj eq_refl Age) G) as [X Z].
     destruct (PipelineIntegerBefore.inputs _ _ _ _ L E N0 K F I Y O) as [W V].
     change (word st 215200=src false) in W. change (word st 215215=src true) in V. fold st in X,Z. rewrite <-W,<-V,<-X,<-Z,<-Ha,<-Hb. exact R.
   + assert (Av:PipelineOperandGrant.available s j i q x).
     { intro V. exact (clean t m u q false B ltac:(lia) G No (or_intror (conj O eq_refl)) V). }
     pose proof (proj1 (PipelineOperandGrant.issued _ _ _ _ t m q u L E N Normal B ltac:(lia) U G
        (or_introl O) (fun _=>Av))) as X.
     fold i x in X. rewrite O in X.
     pose proof (PipelineIntegerBefore.first_operand _ _ _ _ L E N0 K F I Y O) as W.
     change (NpcDeepLdIqFeed.src1 (fst(s q)) u=word st 215200) in X.
     change (word st 215200=src false) in W. rewrite <-W,<-X,<-Ha. exact (immediate_unused _ _ _ _ O R).
Qed.
Let v:=PipelineRegisterReference.version old j i x false.
Let w:=PipelineRegisterReference.version old j i x true.
Definition constant_m:=x mod 128=51 /\ bitSlice x 25 32=1 /\
 let f:=bitSlice x 12 15 in
 (0<=f<4 /\ (snd v=0 \/ snd w=0)) \/
 (4<=f<6 /\ snd w=0) \/
 (6<=f<8 /\ (snd v=0 \/ snd v=snd w /\ StqDataVersion.fetch s v=StqDataVersion.fetch s w)).
Lemma constant_dec:constant_m \/ ~constant_m.
Proof. unfold constant_m;cbv zeta. lia. Qed.
Lemma force (rel:Z->Z->Prop) y:x mod 128=51 ->
 (forall read:nat*Z->Z,(forall a,snd a=0 -> read a=0) ->
 (forall a b,snd a=snd b -> StqDataVersion.fetch s a=StqDataVersion.fetch s b -> read a=read b) ->
 rel (read v) (read w)) ->
 (forall a b,rel a b -> eval x a b y) -> check.
Proof.
 intros O Read Val. destruct exists_grant as (a&b&H). exists a,b,y. split;[exact H|].
 destruct H as (t&m&p&u&q&B&P&Cl&U&En&Id&Q&G&->&->).
 destruct (PipelineOperands.issued _ _ _ _ rel L E N Normal O Read t m B p P Cl u U En Id q (age _ _ _ Q) G) as [X Z].
 destruct (PipelineIntegerBefore.inputs _ _ _ _ L E N0 K F I Y O) as [W V].
 rewrite W,V in Z. exact (conj (Val _ _ X) (Val _ _ Z)).
Qed.
Lemma mul_zero c:ExMulLookup.encoding x c -> snd v=0 \/ snd w=0 -> check.
Proof.
 intros Enc Zero. apply (force (fun a b=>a=0 \/ b=0) 0 (proj1 Enc)).
 - intros read Z _. destruct Zero;[left|right];now apply Z.
 - intros a b R. assert (Y0:HumaMul.expected c a b=0).
   { unfold HumaMul.expected,HumaMul.product. destruct R as [->| ->];
       destruct c;cbn [HumaMul.s1 HumaMul.s2 HumaMul.operand];
       try rewrite Z.mul_0_r;reflexivity. }
   rewrite <-Y0. exact (mul _ _ _ c Enc).
Qed.
Lemma remainder_zero sign a b:a=0 \/ a=b -> fst (Divider.reference sign a b)=0.
Proof.
 unfold Divider.reference. destruct (b=?0) eqn:B.
 - apply Z.eqb_eq in B. cbn [fst]. lia.
 - cbn [fst]. intros [->| ->].
   + assert (Z0:Divider.number sign 0=0) by (destruct sign;reflexivity).
     rewrite Z0. destruct (Z.eq_dec (Divider.number sign b) 0) as [->|H];[reflexivity|].
     rewrite Z.rem_0_l by exact H. reflexivity.
   + destruct (Z.eq_dec (Divider.number sign b) 0) as [->|H];[reflexivity|].
     rewrite Z.rem_same by exact H. reflexivity.
Qed.
Theorem long_fixed:constant_m -> check.
Proof.
 intros (O&Hi&Cases). set (f:=bitSlice x 12 15) in *.
 destruct Cases as [[B Zero]|[[B Zero]|[B Zero]]].
 - assert (f=0 \/ f=1 \/ f=2 \/ f=3) as [H|[H|[H|H]]] by lia.
   + exact (mul_zero HumaMul.MUL (conj O (conj H Hi)) Zero).
   + exact (mul_zero HumaMul.MULH (conj O (conj H Hi)) Zero).
   + exact (mul_zero HumaMul.MULHSU (conj O (conj H Hi)) Zero).
   + exact (mul_zero HumaMul.MULHU (conj O (conj H Hi)) Zero).
 - apply (force (fun _ b=>b=0) (2^32-1) O).
   + intros read R _. exact (R _ Zero).
   + intros a b ->. assert (Enc:PipelineDivide.encoding x) by (split;[exact O|split;[exact Hi|fold f;lia]]).
     pose proof (divrem x a 0 Enc) as H. fold f in H.
     assert (f=4 \/ f=5) as [Eq|Eq] by lia;rewrite Eq in H;exact H.
 - apply (force (fun a b=>a=0 \/ a=b) 0 O).
   + intros read R Same. destruct Zero as [Z|[Z J]];[left;exact (R _ Z)|right;exact (Same _ _ Z J)].
   + intros a b R. assert (Enc:PipelineDivide.encoding x) by (split;[exact O|split;[exact Hi|fold f;lia]]).
     pose proof (divrem x a b Enc) as H. fold f in H.
     assert (f=6 \/ f=7) as [Eq|Eq] by lia;rewrite Eq in H.
     * rewrite <-(remainder_zero true a b R). exact H.
     * rewrite <-(remainder_zero false a b R). exact H.
Qed.
End Report.
End PipelineIntegerGrant.
