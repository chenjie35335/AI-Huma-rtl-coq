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
From Huma Require Import HumaDutPipelineIntegerBits HumaDutPipelineIntegerGrant HumaDutPipelineIntegerConstant.
From Huma Require Import HumaDutPipelineIntegerRaised HumaDutPipelineIntegerGrowth
 HumaDutPipelineIntegerCross HumaDutPipelineIntegerDelta.
From Huma Require Import HumaDutPipelineIntegerMonotone HumaDutPipelineIntegerHigh
 HumaDutPipelineIntegerSigned HumaDutPipelineIntegerUnsigned.
From Huma Require Import HumaDutPipelineIntegerMultiply HumaDutPipelineIntegerWbBits.
From Huma Require Import HumaDutPipelineImmSaturated HumaDutPipelineOperands HumaDutPipelineIntegerBundle
 HumaDutIrqExact HumaDutPipelineFetchReport HumaDutPipelineTrapEvent HumaDutPipelineDirect.
Module PipelineRegSaturated.
Import PipelineIntegerBits PipelineIntegerRaised PipelineIntegerGrowth.

Definition ordinary f g u v :=
 if f=?6 then Z.lor u v=?2^32-1 else
 if f=?2 then (u=?2^32-1) && (2^31<=?v) else
 if f=?3 then u=?2^32-1 else
 if f=?1 then (v mod 32=?31) && (u mod 2=?1) else
 if f=?5 then ((v mod 32=?31) && (2^31<=?u)) || ((g=?32) && (u=?2^32-1)) else false.
Definition long f u v same :=
 if f=?1 then (2^31<=?u) && (2^31<=?v) && ((2^32-u)*(2^32-v)<?2^32) else
 if f=?2 then (u=?2^32-1) && (0<?v) else
 if f=?4 then same && (0<?u) else
 if f=?5 then (same && (0<?u)) || ((u=?2^32-1) && (2^31<=?v)) else
 if f=?6 then v=?2^32-1 else false.
Definition safe x u v same :=
 let g:=bitSlice x 25 32 in let f:=bitSlice x 12 15 in
 if g=?1 then long f u v same else ordinary f g u v.
Lemma bor a b u v:up a u -> up b v -> Z.lor u v=2^32-1 ->
 alu ExAlu.OR a b u v.
Proof.
 intros A B E. apply (proj2 (operation _ _ _ _ _ A B)).
 intros p P. pose proof (f_equal (fun z=>Z.testbit z p) E) as H. cbn beta in H.
 change (2^32-1) with (Z.ones 32) in H. rewrite Z.lor_spec,Z.ones_spec_low in H by lia.
 intros [[[_ D] Y]|[[_ D] Y]];rewrite D,Y in H;discriminate H.
Qed.
Lemma low b v:up b v -> v mod 32=31 -> bitSlice b 0 5=31 /\ bitSlice v 0 5=31.
Proof.
 intros [Or _] V. pose proof (proj1 (PipelineIntegerWbBits.low b v 5 ltac:(lia) Or)) as R.
 change (v mod 32<=b mod 32) in R. pose proof (Z.mod_pos_bound b 32 ltac:(lia)).
 rewrite !bitSlice_alt by lia. unfold bitSlice'. rewrite !Z.div_1_r.
 change (b mod 32=31 /\ v mod 32=31). lia.
Qed.
Lemma ones a u b v:up a u -> u=2^32-1 ->
 shift ShiftRef.SRA a (bitSlice b 0 5) u (bitSlice v 0 5).
Proof.
 intros (_&U&A) E. assert (a=u) by lia. subst a.
 apply shift_ok. unfold ShiftRef.result. rewrite signed by lia.
 rewrite (proj2 (Z.ltb_ge u (2^31)) ltac:(lia)).
 replace (u-2^32) with (-1) by lia.
 assert (Sat:forall n,0<=n -> Z.shiftr (-1) n= -1).
 { intros n N. rewrite Z.shiftr_div_pow2 by lia. symmetry.
   pose proof (Z.pow_pos_nonneg 2 n ltac:(lia) N).
   apply Z.div_unique with (r:=2^n-1);[left;lia|lia]. }
 rewrite (Sat _ (proj1 (bitSlice_bounds 0 5 b))),(Sat _ (proj1 (bitSlice_bounds 0 5 v))). reflexivity.
Qed.
Lemma mulh a b u v:up a u -> up b v -> 2^31<=u -> 2^31<=v -> (2^32-u)*(2^32-v)<2^32 ->
 product HumaMul.MULH a b u v.
Proof.
 intros (_&U&A) (_&V&B) X Y H.
 assert (Zero:forall x y,u<=x<=a -> v<=y<=b -> HumaMul.expected HumaMul.MULH x y=0).
 { intros x y C D.
   change ((SeqCompare.signed x*SeqCompare.signed y/2^32) mod 2^32=0).
   rewrite !signed by lia.
   rewrite (proj2 (Z.ltb_ge x (2^31)) ltac:(lia)), (proj2 (Z.ltb_ge y (2^31)) ltac:(lia)).
   replace ((x-2^32)*(y-2^32)) with ((2^32-x)*(2^32-y)) by ring.
   rewrite Z.div_small;[reflexivity|]. split;[apply Z.mul_nonneg_nonneg;lia|].
   eapply Z.le_lt_trans;[|exact H]. apply Z.mul_le_mono_nonneg;lia. }
 apply product_ok. rewrite (Zero a b ltac:(lia) ltac:(lia)),(Zero u v ltac:(lia) ltac:(lia)). reflexivity.
Qed.
Lemma mulhsu a b u v:up a u -> up b v -> u=2^32-1 -> 0<v ->
 product HumaMul.MULHSU a b u v.
Proof.
 intros (_&U&A) (_&V&B) X Y. assert (a=u) by lia. subst a.
 assert (Neg:forall x,v<=x<=b -> SeqCompare.signed u*x/2^32= -1).
 { intros x C. rewrite signed by lia. rewrite (proj2 (Z.ltb_ge u (2^31)) ltac:(lia)).
   symmetry. apply Z.div_unique with (r:=2^32-x);[left;lia|rewrite X;ring]. }
 apply product_ok. change ((SeqCompare.signed u*b/2^32) mod 2^32=(SeqCompare.signed u*v/2^32) mod 2^32).
 rewrite (Neg b ltac:(lia)),(Neg v ltac:(lia)). reflexivity.
Qed.
Lemma self sign a u:up a u -> 0<u -> divide sign false a a u u.
Proof.
 intros (_&U&A) X. assert (One:forall x,u<=x<=a -> quotient sign x x=1).
 { intros x B. unfold quotient. rewrite (proj2 (Z.eqb_neq x 0) ltac:(lia)).
   apply Z.quot_same. destruct sign.
   - exact (proj2 (proj2 (PipelineIntegerSigned.bounds x ltac:(lia))) ltac:(lia)).
   - change (x<>0);lia. }
 unfold divide. rewrite (One a ltac:(lia)),(One u ltac:(lia)). reflexivity.
Qed.
Lemma divu a b u v:up a u -> up b v -> u=2^32-1 -> 2^31<=v -> divide false false a b u v.
Proof.
 intros (_&U&A) (_&V&B) X Y. assert (a=u) by lia. subst a.
 assert (One:forall x,v<=x<=b -> quotient false u x=1).
 { intros x C. unfold quotient. rewrite (proj2 (Z.eqb_neq x 0) ltac:(lia)).
   change (Z.quot u x=1). rewrite Z.quot_div_nonneg by lia. symmetry.
   apply Z.div_unique with (r:=u-x);[left;lia|lia]. }
 unfold divide. rewrite (One b ltac:(lia)),(One v ltac:(lia)). reflexivity.
Qed.
Lemma rem a b u v:up b v -> v=2^32-1 -> divide true true a b u v.
Proof.
 intros (_&V&B) X. assert (b=v) by lia. subst b.
 unfold divide,remainder. rewrite (proj2 (Z.eqb_neq v 0) ltac:(lia)).
 rewrite X. change (Divider.number true (2^32-1)) with (-1).
 rewrite !(Z.rem_opp_r _ 1),!Z.rem_1_r by lia. reflexivity.
Qed.
Lemma criteria x a b u v same:x mod 128=51 -> up a u -> up b v ->
 (same=true -> a=b /\ u=v) -> safe x u v same=true ->
 PipelineIntegerDelta.unchanged x a b u v.
Proof.
 intros O A B J S0. pose proof A as (_&U&X). pose proof B as (_&V&Y).
 unfold safe in S0;cbv zeta in S0.
 unfold PipelineIntegerDelta.unchanged. repeat apply conj.
 - intros c [_ [F G]]. rewrite F,G in S0. destruct c;try discriminate.
   apply bor;try assumption. apply Z.eqb_eq. exact S0.
 - intros c [_ [F G]]. rewrite F,G in S0. destruct c;unfold PipelineIntegerBits.compare,num;cbv beta iota.
   + change (((u=?2^32-1) && (2^31<=?v))=true) in S0.
     rewrite andb_true_iff,Z.eqb_eq,Z.leb_le in S0.
     rewrite !signed by lia.
     rewrite (proj2 (Z.ltb_ge a (2^31)) ltac:(lia)),(proj2 (Z.ltb_ge b (2^31)) ltac:(lia)),
       (proj2 (Z.ltb_ge u (2^31)) ltac:(lia)),(proj2 (Z.ltb_ge v (2^31)) ltac:(lia));lia.
   + change ((u=?2^32-1)=true) in S0. apply Z.eqb_eq in S0;lia.
 - intros c [_ [F G]]. rewrite F,G in S0. destruct c.
   + change (((v mod 32=?31) && (u mod 2=?1))=true) in S0.
     rewrite andb_true_iff,!Z.eqb_eq in S0. destruct (low _ _ B (proj1 S0)) as [R T]. rewrite R,T.
     apply PipelineImmSaturated.left;[exact A|lia|exact (proj2 S0)].
   + change ((((v mod 32=?31) && (2^31<=?u)) || (false && (u=?2^32-1)))=true) in S0.
     rewrite orb_false_r,andb_true_iff,Z.eqb_eq,Z.leb_le in S0.
     destruct (low _ _ B (proj1 S0)) as [R T]. rewrite R,T.
     apply PipelineImmSaturated.right;auto;lia.
   + change ((((v mod 32=?31) && (2^31<=?u)) || (true && (u=?2^32-1)))=true) in S0.
     rewrite orb_true_iff,andb_true_iff,andb_true_l,!Z.eqb_eq,Z.leb_le in S0.
     destruct S0 as [S0|S0];[|exact (ones _ _ _ _ A S0)].
     destruct (low _ _ B (proj1 S0)) as [R T]. rewrite R,T.
     apply PipelineImmSaturated.right;auto;lia.
 - intros c [_ [F G]]. rewrite F,G in S0. destruct c;try discriminate.
   + change ((((2^31<=?u) && (2^31<=?v)) && ((2^32-u)*(2^32-v)<?2^32))=true) in S0.
     rewrite !andb_true_iff,!Z.leb_le,Z.ltb_lt in S0. apply mulh;tauto.
   + change (((u=?2^32-1) && (0<?v))=true) in S0.
     rewrite andb_true_iff,Z.eqb_eq,Z.ltb_lt in S0. apply mulhsu;tauto.
 - intros [_ [G F]]. rewrite G in S0.
   assert (Cases:bitSlice x 12 15=4 \/ bitSlice x 12 15=5 \/ bitSlice x 12 15=6 \/ bitSlice x 12 15=7) by lia.
   destruct Cases as [R|[R|[R|R]]];rewrite R in *;try discriminate.
   + change ((same && (0<?u))=true) in S0. rewrite andb_true_iff,Z.ltb_lt in S0.
     destruct (J (proj1 S0)) as [<- <-]. exact (self true _ _ A (proj2 S0)).
   + change (((same && (0<?u)) || ((u=?2^32-1) && (2^31<=?v)))=true) in S0.
     rewrite orb_true_iff,!andb_true_iff,Z.ltb_lt,Z.eqb_eq,Z.leb_le in S0.
     destruct S0 as [H|H].
     * destruct (J (proj1 H)) as [<- <-]. exact (self false _ _ A (proj2 H)).
     * exact (divu _ _ _ _ A B (proj1 H) (proj2 H)).
   + change ((v=?2^32-1)=true) in S0. apply Z.eqb_eq in S0. exact (rem _ _ _ _ B S0).
 - intros [W _];lia.
 - intros c [W _];lia.
 - intros c [W _];lia.
 - intros c [W _];lia.
Qed.
Lemma identical x a b:PipelineIntegerDelta.unchanged x a b a b.
Proof.
 unfold PipelineIntegerDelta.unchanged. repeat apply conj.
 - intros c _. apply alu_ok;reflexivity.
 - intros c _. apply compare_ok;reflexivity.
 - intros c _. apply shift_ok;reflexivity.
 - intros c _. apply product_ok;reflexivity.
 - intro. apply PipelineIntegerDelta.div_ok;reflexivity.
 - intro. unfold none32. rewrite Z.sub_diag. reflexivity.
 - intros c _. apply alu_ok;reflexivity.
 - intros c _. apply compare_ok;reflexivity.
 - intros c _. apply shift_ok;reflexivity.
Qed.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let ver b:=PipelineRegisterReference.version old j i x b.
Let src b:=StqDataVersion.fetch s (ver b).
Definition same:=(snd (ver false)=?snd (ver true)) && (src false=?src true).
Definition fixed b:=(snd (ver b)=?0) || (src b=?2^32-1).
Definition closed:=(x mod 128=?51) &&
 ((fixed false && fixed true) || safe x (src false) (src true) same).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Let N0:StqFastTypeQNoA.rv32im s j:=fun t m T=>N t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis K:GprPositiveLookup.encoding x.
Hypothesis T:LdEnable.trap old=false.
Hypothesis A:CsrIrq.arbitration old st.
Let I:=proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 A).
Let F:=PipelineIntegerBundle.quiet _ _ _ _ L E N K T.
Let Y:=proj1 (PipelineFetchReport.integer25 _ _ _ _ L E N0 F I K)
 (proj1 (proj2 (PipelineTrapEvent.arbitration _ _ _ _ L E) A)).
Let D:PipelineArithmetic.decoded env s j:=conj (PipelineFetchReport.integer_clear _ _ _ _ L E N0 F I K Y) K.
Let Normal:=PipelineArithmetic.normal_clear _ _ _ _ L N0 E D.
Lemma read a b:x mod 128=51 -> PipelineIntegerGrant.grant env s j a b ->
 (snd (ver false)=0 -> a=0) /\ (snd (ver true)=0 -> b=0) /\ (same=true -> a=b /\ src false=src true).
Proof.
 intros O (t&m&p&u&q&B&P&Cl&U&En&Id&Q&G&->&->).
 refine (proj1 (PipelineOperands.issued _ _ _ _
   (fun a b=>(snd (ver false)=0 -> a=0) /\ (snd (ver true)=0 -> b=0) /\ (same=true -> a=b /\ src false=src true))
   L E N0 Normal O _ t m B p P Cl u U En Id q (PipelineIntegerGrant.age _ _ _ _ _ _ Q) G)).
 intros r Z Eq. split;[apply Z|]. split;[apply Z|].
 unfold same. rewrite andb_true_iff,!Z.eqb_eq. intros [R V]. split;[apply Eq|];assumption.
Qed.
Lemma unchanged a b:x mod 128=51 -> PipelineIntegerGrant.grant env s j a b ->
 (fixed false && fixed true || safe x (src false) (src true) same)=true ->
 PipelineIntegerDelta.unchanged x a b (src false) (src true).
Proof.
 intros O G H. destruct (PipelineIntegerRaised.grant _ _ _ _ L E N K T A a b G (or_introl O)) as [U V].
 specialize (V O). destruct (read _ _ O G) as [P [Q J]].
 apply orb_true_iff in H as [Both|S0];[|exact (criteria _ _ _ _ _ _ O U V J S0)].
 assert (Fixed:forall d y,up y (src d) -> (snd (ver d)=0 -> y=0) -> fixed d=true -> y=src d).
 { intros d y (_&Range&Bound) Z. unfold fixed. rewrite orb_true_iff,!Z.eqb_eq. intros [X|X];[|lia].
   rewrite (Z X). unfold src,StqDataVersion.fetch. rewrite X. reflexivity. }
 apply andb_true_iff in Both as [W R]. rewrite (Fixed _ _ U P W),(Fixed _ _ V Q R). apply identical.
Qed.
Theorem clear:closed=true -> PipelineIntegerMultiply.check env s j.
Proof.
 unfold closed. rewrite andb_true_iff,Z.eqb_eq. intros [O H] _ _ _ a b G.
 destruct (PipelineIntegerRaised.grant _ _ _ _ L E N K T A a b G (or_introl O)) as [U V].
 exact (proj1 (PipelineIntegerMultiply.criteria x _ _ _ _ U V)
   (proj1 (PipelineIntegerMonotone.criteria x _ _ _ _ U V) (unchanged _ _ O G H))).
Qed.
End Trace.
End PipelineRegSaturated.
From Huma Require Import HumaDutPipelineBranch HumaDutPipelineBranchDelta HumaDutPipelineStoreExtra
 HumaDutPipelineLoadExtra HumaDutStqFastTypeStore HumaDutLoadHistory HumaDutStqProtocol HumaDutNpcDeepVector.
Module PipelineRegRisk.
Definition consumers:=PipelineImmRisk.consumers.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Hypothesis T:LdEnable.trap old=false.
Hypothesis A:CsrIrq.arbitration old st.
Theorem closed:PipelineRegSaturated.closed env s j=true -> consumers env s j.
Proof.
 intro H. pose proof (proj1 (andb_true_iff _ _) H) as [O _]. apply Z.eqb_eq in O.
 unfold consumers,PipelineImmRisk.consumers;cbv zeta;fold i x. fold i x in O.
 split;[intro K;exact (PipelineRegSaturated.clear _ _ _ _ L E N K T A H)|].
 split;[intros [Z0 _];unfold NpcDeepVector.legal in Z0;lia|].
 split;intro K;[pose proof (StqFastTypeStore.store_opcode _ K)|pose proof (StqFastTypeStore.load_opcode _ K)];lia.
Qed.
Theorem exact:consumers env s j <->
 (PipelineRegSaturated.closed env s j=false -> consumers env s j).
Proof.
 split;[auto|]. intro H. destruct (PipelineRegSaturated.closed env s j) eqn:C;[exact (closed C)|exact (H eq_refl)].
Qed.
End Trace.
End PipelineRegRisk.
