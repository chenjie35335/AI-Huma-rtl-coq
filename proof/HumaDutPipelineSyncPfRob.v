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
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadReport HumaDutStqFastTypeStore HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadPayload.
From Huma Require Import HumaDutStqDataVersion HumaDutAddMove.
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgIssue HumaDutExLoadLast
 HumaDutExLoadRetire HumaDutPipelineLoadEffective HumaDutPipelineLoadPaHistory HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineLoadPaRoute HumaDutPipelineLoadAgOwner
 HumaDutPipelineLoadAgSent HumaDutPipelineLoadAgLatch HumaDutPipelineLoadAgStay HumaDutCsrPathFlow
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutGprOriginLink HumaDutGprLastOp
 HumaDutStqFastTypeRetire HumaDutWbRobNonzero HumaDutGprPositive HumaDutWbRobOrdinary
 HumaDutOrdinaryEntry HumaDutStqWrite.
From Huma Require Import HumaDutLoadCore HumaDutGuard HumaDutPipelineLoadPfEdge HumaDutPipelineLoadPfFold HumaDutRobFlags HumaDutSqNextFields HumaDutRobDoneCursor HumaDutRobDonePort HumaDutSqNextEntries HumaDutWbRobRest HumaDutDest HumaDutExLoadTimeline HumaDutWbRobEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutLdEnable.
From Huma Require Import HumaDutPipelineSyncPfFold HumaDutPipelineSyncPfAlloc HumaDutPipelineSyncPfPorts
 HumaDutPipelineLoadPfFlow HumaDutStqFastTypeQBFRegister HumaDutWbRobEnqueue HumaDutWbRobCommit
 HumaDutWbRobGeneration HumaDutRobDoneHistory HumaDutWbRobOwned HumaDutExLoadMux
 HumaDutTrapPriority HumaDutTrapAgreement HumaDutStatusBits HumaDutReadZero.
From Huma Require Import HumaDutCsrIrq.
Module PipelineSyncPfRob.
Import Bus LoadLogic PipelineLoadPfFold PipelineLoadPfEdge PipelineSyncPfPorts.
Lemma ready start env s j n:
 DutTrace.legal start env s (S j) -> (n<128)%nat ->
 flag (fst(s j)) PhysicalGuard.running=true -> WbRobEdge.replaced (fst(s j)) n=true ->
 clean (fst(s(S j))) n.
Proof.
 intros L N On X. unfold clean,flag.
 change ((word (fst(s(S j))) (key n true)=?1,word (fst(s(S j))) (key n false)=?1)=(false,false)).
 rewrite (PipelineSyncPfAlloc.allocated _ _ _ _ n true L N On X),(PipelineSyncPfAlloc.allocated _ _ _ _ n false L N On X). reflexivity.
Qed.
Lemma step start env s j n:
 DutTrace.legal start env s (S j) -> (n<128)%nat ->
 flag (fst(s j)) PhysicalGuard.running=true -> WbRobEdge.replaced (fst(s j)) n=false ->
 clean (fst(s j)) n -> PipelineSyncPfFold.quiet (fst(s j)) (WbRobRest.suffix (WbRobEdge.entry n)) ->
 clean (fst(s(S j))) n.
Proof.
 intros L N On X C Q. destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (d&H&R).
 unfold clean,flag. change ((word (fst(s(S j))) (key n true)=?1,word (fst(s(S j))) (key n false)=?1)=(false,false)).
 rewrite (capture _ _ _ _ n true L N On X),(capture _ _ _ _ n false L N On X).
 exact (PipelineSyncPfFold.retained d _ H R _ N C Q).
Qed.
Theorem window start env s j n t m:
 DutTrace.legal start env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobGeneration.origin env s j n t m ->
 (forall k,(S t<k<j)%nat -> loads (fst(s k)) n) ->
 (forall k,(S t<k<j)%nat -> ~StqFastTypeQBFRegister.memory (fst(s k)) n) ->
 clean (fst(s j)) n.
Proof.
 intros L No O LD STA.
 destruct (WbRobGeneration.held _ _ _ _ _ _ O) as (T&N&_).
 destruct O as [[_ [Run Idle]] A].
 assert (All:forall k,(S t<k<=j)%nat -> clean (fst(s k)) n).
 { intros k [K B]. induction K as [|k K IH].
   - pose proof (WbRobRetained.prefix _ _ _ _ (S (S t)) L T) as Lt.
     destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ Lt)) as [d H].
     exact (ready _ _ _ _ _ Lt N
       (WbRobCommit.running _ _ _ _ (DutEdge.previous _ _ _ _ Lt) (proj1 (Run (S t) ltac:(lia))))
       (proj1 (WbRobEnqueue.selected _ _ _ _ H N A))).
   - pose proof (WbRobRetained.prefix _ _ _ _ (S k) L B) as Lk.
     pose proof (DutEdge.previous _ _ _ _ Lk) as P.
     pose proof (proj1 (Run k ltac:(lia))) as Power.
     apply (step _ _ _ _ _ Lk N (WbRobCommit.running _ _ _ _ P Power) (Idle k ltac:(lia)) (IH ltac:(lia))).
     exact (PipelineSyncPfPorts.clear _ _ _ _ _ P ltac:(intros a b U;apply No;lia)
       ltac:(lia) Power N (LD k ltac:(lia)) (STA k ltac:(lia))). }
 exact (All j ltac:(lia)).
Qed.
Lemma read start env s j i:
 DutTrace.legal start env s j -> (0<j)%nat -> (i<8)%nat ->
 clean (fst(s j)) (RobPhysical.index (fst(s j)) i) ->
 RobFlags.on (fst(s j)) i 14=false /\ RobFlags.on (fst(s j)) i 13=false.
Proof.
 intros L J I X. destruct j as [|j];[lia|]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (RobCursor.on_trace _ _ _ _ L) as V. set (st:=fst(s(S j))) in *.
 set (n:=RobPhysical.index st i) in *.
 assert (N:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ V I)).
 assert (A:(n mod 8 < 8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (B:(n/8 < 16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 change ((StqWrite.cut (word st (Dest.row i)) 14 1=?1)=false /\
         (StqWrite.cut (word st (Dest.row i)) 13 1=?1)=false).
 rewrite (RobPhysical.read _ _ _ H V I).
 unfold clean in X. injection X as X1 X2. split.
 - exact (eq_trans (f_equal (fun t:Z=>t=?1) (SqNextFields.read d st H (n mod 8) (n/8) 14 (PipelineLoadPfEdge.key n true) 1 A B ltac:(reflexivity))) X1).
 - exact (eq_trans (f_equal (fun t:Z=>t=?1) (SqNextFields.read d st H (n mod 8) (n/8) 13 (PipelineLoadPfEdge.key n false) 1 A B ltac:(reflexivity))) X2).
Qed.
Lemma retain x y i:0<=i<12 -> Z.testbit (TrapPriority.masked x y) i=true -> Z.testbit x i=true.
Proof.
 intro B. unfold TrapPriority.masked,TrapPriority.clip,TrapPriority.sz,szBAnd,szNorm,szNormZ.
 cbn [zof szof snof]. rewrite !Z.max_id.
 rewrite Z.land_spec,!Z.mod_pow2_bits_low,Z.land_spec,!Z.mod_pow2_bits_low by lia.
 rewrite !andb_true_iff. tauto.
Qed.
Local Opaque TrapPriority.masked.
Lemma low x i : 0<=i<12 -> Z.testbit (TrapPriority.first x) i=true -> Z.testbit x i=true.
Proof. intros B T. exact (retain _ _ _ B T). Qed.
Lemma pick_bit x y z u p i:0<=i<2 ->
 Z.testbit (parts x (parts (parts y (parts z p 1 3) 2 4) u 6 4) 2 10) (4+i)=true ->
 Z.testbit p i=true.
Proof.
 intros I B.
 rewrite (StatusBits.part_bit _ _ 2 10 (4+i) ltac:(lia) ltac:(lia)),(proj2 (Z.ltb_lt (4+i) 10) ltac:(lia)) in B.
 rewrite (StatusBits.part_bit _ _ 6 4 (4+i) ltac:(lia) ltac:(lia)),(proj2 (Z.ltb_ge (4+i) 4) ltac:(lia)) in B.
 replace (4+i-4) with i in B by lia.
 rewrite (StatusBits.part_bit _ _ 2 4 i ltac:(lia) ltac:(lia)),(proj2 (Z.ltb_lt i 4) ltac:(lia)) in B.
 rewrite (StatusBits.part_bit _ _ 1 3 i ltac:(lia) ltac:(lia)),(proj2 (Z.ltb_lt i 3) ltac:(lia)) in B.
 exact B.
Qed.
Lemma selected k p a b c i:0<=i<2 -> Z.testbit (TrapPriority.select k p a b c) (4+i)=true ->
 Z.testbit p i=true.
Proof.
 intros I B. pose proof (low _ (4+i) ltac:(lia) B) as C.
 pose proof (retain _ _ (4+i) ltac:(lia) C) as T.
 exact (pick_bit _ _ _ _ _ _ I T).
Qed.
Theorem excluded init env s j:
 DutTrace.legal init env s j -> (0<j)%nat ->
 let st:=fst(s j) in clean st (RobPhysical.index st O) -> ~(word st 89888=16 \/ word st 89888=32).
Proof.
 intros L J st C. destruct (read _ _ _ _ O L J ltac:(lia) C) as [A B].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite (TrapPriority.encoded d st H).
 intros [T|T].
 - pose proof (selected (RobFlags.kind st O) (TrapPriority.pages st) (RobFlags.on st O 12) (CsrIrq.taken st) (flag st 89879) 0 ltac:(lia) ltac:(rewrite T;reflexivity)) as P.
   rewrite TrapAgreement.page_slice in P by lia. exact (Bool.diff_true_false (eq_trans (eq_sym P) B)).
 - pose proof (selected (RobFlags.kind st O) (TrapPriority.pages st) (RobFlags.on st O 12) (CsrIrq.taken st) (flag st 89879) 1 ltac:(lia) ltac:(rewrite T;reflexivity)) as P.
   rewrite TrapAgreement.page_slice in P by lia. exact (Bool.diff_true_false (eq_trans (eq_sym P) A)).
Qed.
End PipelineSyncPfRob.
