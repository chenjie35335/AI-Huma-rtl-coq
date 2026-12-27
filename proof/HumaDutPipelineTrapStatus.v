From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutGrant HumaDutSqNormal HumaDutSeqTotal HumaDutUpstream
  HumaDutChecker HumaDutPriority HumaDutLdStep HumaDutRobWrite HumaDutWalkTrace
  HumaDutFence HumaDutSafety.
From Huma Require Import HumaDutIrqFront HumaDutFetchValid HumaDutTransactions
  HumaDutWalkBank0 HumaDutWalkBank1 HumaDutWalkBank2 HumaDutReadTrace HumaDutTrapEffects.
From Huma Require Import HumaDutRetirement HumaDutModeStep HumaDutModePolicy HumaDutNoWrite HumaDutRedirectStep HumaDutDirectTrap HumaDutIrqPolicy.
From Huma Require Import HumaDutPc HumaDutModeRef HumaDutModeEvent HumaDutModeDut
  HumaDutIrqTarget HumaDutIrqVector HumaDutIrqExact HumaDutIrqSources HumaDutWbBase.
From Huma Require Import HumaDutCsrCause.
From Huma Require Import HumaDutCauseRef.
From Huma Require Import HumaDutCauseStep HumaDutIrqTval.
From Huma Require Import HumaDutIrqHold HumaDutIrqBits HumaDutIrqPack HumaDutIrqCapture HumaDutInput.
From Huma Require Import HumaDutIrqAllow HumaDutModeTrace HumaDutIrqWinner HumaDutIrqWindow HumaDutReclaim.
From Huma Require Import HumaDutStatusBits HumaCsrChecker.
Import StatusBits.
Local Open Scope Z_scope.
From Huma Require Import HumaDutStatusData.
Import StatusData.
From Huma Require Import HumaDutStatusGate.
From Huma Require Import HumaDutPipelineTrapBank HumaDutPipelineTrapFields HumaDutModeNextRef HumaDutModeNextTrap HumaDutStatusRef HumaDutStatusDut HumaDutCsrNormalStatus.
Module PipelineTrapStatus.
Import StatusDut.
Import StatusGate.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Hypothesis I:CsrIrq.taken st=false.
Hypothesis T:CsrIrq.synchronous st=true.
Hypothesis N:TrapAgreement.mismatch st=false.
Lemma controls : B 57101 false /\ B 57105 false /\ B 57123 true.
Proof.
  destruct (proj2 (ModeDut.controls d st H)) as [A C].
  assert (E:TrapLogic.selected st 2 = false /\ TrapLogic.selected st 3 = false).
  { unfold TrapLogic.selected,TrapLogic.bit_set,TrapLogic.event.
    cbn [pick key offset].
    destruct (ModeNextTrap.possible d st H I T N) as [X _].
    destruct X as [X|[X|[X|[X|[X|[X|[]]]]]]];rewrite <- X;split;reflexivity. }
  rewrite (proj1 E) in A. rewrite (proj2 E) in C.
  split;[exact A|split;[exact C|]].
  pose proof (gate_or d st H 57121 352 191 57020 57099 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 57020 343 16 ltac:(vm_compute;auto)) (PipelineTrapBank.supervisor d st H I T N)) as G.
  rewrite orb_negb_r in G.
  exact (gate_or d st H 57123 356 162 57122 57105 _ _ ltac:(vm_compute;reflexivity)
    (gate_or d st H 57122 355 274 57121 57101 _ _ ltac:(vm_compute;reflexivity) G A) C).
Qed.
Lemma path : good d st 32 (node 57131) (saved st).
Proof.
  destruct controls as [X [Y _]].
  pose proof (gated _ _ H 57124 346 63 57020 msave _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 57020 343 16 ltac:(vm_compute;auto)) (ms _ _ H)) as M.
  pose proof (gated _ _ H 57126 352 192 57099 ssave _ _ ltac:(vm_compute;reflexivity)
    (PipelineTrapBank.supervisor d st H I T N) (ss _ _ H)) as S.
  pose proof (gated _ _ H 57128 355 275 57101 mrestore _ _ ltac:(vm_compute;reflexivity) X (mr _ _ H)) as U.
  pose proof (gated _ _ H 57130 356 163 57105 srestore _ _ ltac:(vm_compute;reflexivity) Y (sr _ _ H)) as V.
  assert (Z0:good d st 32 (node 57127) (saved st)).
  { apply (StatusGate.union _ _ H 57127 355 270 57124 57126 _ _ _ ltac:(vm_compute;reflexivity) M S).
    unfold saved. destruct (flag st 57020);[left|right];split;reflexivity. }
  pose proof (StatusGate.union _ _ H 57129 356 161 57127 57128 _ _ (saved st) ltac:(vm_compute;reflexivity)
    Z0 U (or_introl (conj eq_refl eq_refl))) as Z1.
  exact (StatusGate.union _ _ H 57131 357 306 57129 57130 _ _ (saved st) ltac:(vm_compute;reflexivity)
    Z1 V (or_introl (conj eq_refl eq_refl))).
Qed.
Lemma captured next : DutEdge.updates d st next -> 
  word next 232791 = (saved st).
Proof.
  intro U. assert (F:flag st 57254=false).
  { rewrite (BankRead.grant_value d st H),(PipelineTrapBank.grant d st H I T N). reflexivity. }
  pose proof (gate_or d st H 57375 309 62 57281 57304 _ _ ltac:(vm_compute;reflexivity)
    (IrqHold.disabled d st H 57281 239 57280 942 F ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto))
    (IrqHold.disabled d st H 57304 250 57303 953 F ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto))) as G.
  pose proof (LoadLogic.mux d st H 323634 358 135 32 57123 (node 57131) (node 235490) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) (proj2 (proj2 controls)) path
    (PhysicalPc.get _ _ H 235490 32 848 849 ltac:(vm_compute;auto))) as A.
  pose proof (LoadLogic.mux d st H 323633 359 94 32 57375 (node 57382) (node 323634) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) G (PhysicalPc.get _ _ H 57382 32 325 175 ltac:(vm_compute;auto)) A) as V.
  exact (CsrReadonly.sample d st H next 232791 32 323633 846 825 359 94 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) V).
Qed.
End Circuit.
Section Spec.
Variables d st:State.
Hypothesis H:observed d st.
Let x:=word st 232778.
Let m:=word st 232776.
Let toS:=flag st 66481.
Let sel:PhysicalGuard.read d st 66481 toS:= tap_bit d st H 66481 835 245 ltac:(vm_compute;auto).
Lemma choose w k n b c y z : 0<w ->
  row_at cells 835 n = Some (assignment k w (VExprCond (node 66481) b c)) ->
  good d st w b y -> good d st w c z ->
  word st k = (if toS then y else z).
Proof.
 intros W K A B.
 pose proof (proj2 (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _ K W sel A B)) as X.
 unfold word. now rewrite (WbBase.observed_pin _ _ _ _ _ X).
Qed.
Lemma mie: word st 76492 = (if toS then field x 3 1 else 0).
Proof.
 destruct (slice_good d st H 232778 3 1 846 812 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(lia)) as [R X].
 fold x in R,X. change (0<=field x 3 1<2) in R.
 assert (Y:rd d st 76492=value 1 (if toS then field x 3 1 else 0)).
 { apply (compute _ _ H 76492 1 835 677 (VExprBinOp VBinBAnd (node 66481) (StatusRef.s 3 1)) _ ltac:(vm_compute;reflexivity)).
   pose proof sel as J. change (ev d st (node 66481)=value 1 (Z.b2z toS)) in J.
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). unfold StatusRef.s. rewrite X,J.
   assert (K:field x 3 1=0 \/ field x 3 1=1) by lia.
   clear sel J. destruct K as [K|K];rewrite K;destruct toS;reflexivity. }
 unfold word at 1. now rewrite (WbBase.observed_pin _ _ _ _ _ Y).
Qed.
Lemma data:CsrNormalStatus.trap_value st=StatusBits.reference toS x m.
Proof.

  assert (G : forall i n, 0<=i -> 0<n -> i+n<=32 -> good d st n (StatusRef.s i n) (field x i n)).
  { intros i n. apply (slice_good _ _ H _ _ _ 846 812 ltac:(vm_compute;auto)). }
  assert (L:good d st 1 StatusRef.low_mode (field m 0 1)) by
    exact (good_tap d st H 1 (Tap 232776 2 (Some 0) 846 810) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)).
  pose proof (choose 2 76439 673 (StatusRef.s 11 2) (node 232776) _ _ ltac:(lia) ltac:(vm_compute;reflexivity)
    (G 11 2 ltac:(lia) ltac:(lia) ltac:(lia)) (PhysicalPc.get _ _ H 232776 2 846 810 ltac:(vm_compute;auto))) as A.
  pose proof (choose 1 76453 674 StatusRef.low_mode (StatusRef.s 8 1) _ _ ltac:(lia) ltac:(vm_compute;reflexivity)
    L (G 8 1 ltac:(lia) ltac:(lia) ltac:(lia))) as B.
  pose proof (choose 1 76466 675 (StatusRef.s 7 1) (StatusRef.s 3 1) _ _ ltac:(lia) ltac:(vm_compute;reflexivity)
    (G 7 1 ltac:(lia) ltac:(lia) ltac:(lia)) (G 3 1 ltac:(lia) ltac:(lia) ltac:(lia))) as C.
  pose proof (choose 1 76479 676 (StatusRef.s 1 1) (StatusRef.s 5 1) _ _ ltac:(lia) ltac:(vm_compute;reflexivity)
    (G 1 1 ltac:(lia) ltac:(lia) ltac:(lia)) (G 5 1 ltac:(lia) ltac:(lia) ltac:(lia))) as D.
  pose proof (choose 1 76505 678 (RV.lit 1 0) (StatusRef.s 1 1) 0 _ ltac:(lia) ltac:(vm_compute;reflexivity)
    ltac:(split;[lia|reflexivity]) (G 1 1 ltac:(lia) ltac:(lia) ltac:(lia))) as F.
  unfold CsrNormalStatus.trap_value. rewrite A,B,C,D,F,mie. reflexivity.
Qed.
Import CsrNormalStatus.
Lemma reference : PhysicalGuard.active st -> flag st 208728 = false -> flag st 99521 = true ->
  DutTrace.signal st 100484 32 (StatusBits.reference toS x m).
Proof.
  intros [A _] I E.
  pose proof (tap_bit d st H 99521 831 429 ltac:(vm_compute;auto)) as X. rewrite E in X.
  pose proof (tap_bit d st H 208728 160 14 ltac:(vm_compute;auto)) as Y. rewrite I in Y.
  pose proof (mux32 d st H 836 197 79880 99521 trap_data (node 79861) _ _ _
    ltac:(vm_compute;reflexivity) X (tdata d st H) (update d st H)) as W.
  pose proof (mux32 d st H 836 694 79893 104581 (node 79880) (node 232778) true _ _
    ltac:(vm_compute;reflexivity) (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) A)
    W (PhysicalPc.get _ _ H 232778 32 846 812 ltac:(vm_compute;auto))) as B.
  destruct (mux32 d st H 837 283 100484 208728 StatusRef.expr (node 79893) _ _ _
    ltac:(vm_compute;reflexivity) Y (StatusRef.data d st H) B) as [R V].
  rewrite <- data. split;[exact R|]. rewrite <- (proj1 (typed _ _ H 837 283 100484 32 ltac:(vm_compute;auto))). exact V.
Qed.
End Spec.
Theorem ports start env snapshots j :
 DutTrace.legal start env snapshots (S j) ->
 let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
 PhysicalGuard.active st -> CsrIrq.taken old=false -> CsrIrq.synchronous old=true ->
 TrapAgreement.mismatch old=false -> CsrIrq.arbitration old st ->
 ModeNextTrap.aligned old st -> passes st 33 /\ passes st 49.
Proof.
 intros L old st A I T N C M.
 set (i:=Slots.slot (env (S j))).
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (ModeNextTrap.exact _ _ _ _ i L I T N) M) as R. fold old st in R.
 unfold ModePolicy.route in R. rewrite I,T in R.
 assert (F : flag st 208728 = false) by (rewrite (Interrupt.selected d st H A), <- (proj1 C);exact I).
 pose proof (reference d st H A F (eq_trans (eq_sym (proj2 C I)) T)) as X.
 assert (K : LdEnable.trap old = true) by (unfold LdEnable.trap;rewrite I,T;reflexivity).
 pose proof (ModeEvent.last _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L))
    (ModeEvent.flush p old P K)) as Y.
 pose proof (captured p old P I T N st U) as D.
 destruct (ModeTrace.captured _ _ _ _ L) as [Q [_ Z0]].
 fold old st in Q,Z0. rewrite Q,Z0 in X. unfold TrapLogic.mode in X.
 unfold StatusDut.saved in D. rewrite R,negb_involutive in D.
 assert (W:passes st 33).
 { apply (CsrRoute.on_trace _ _ _ _ _ _ L pin33 ltac:(lia)).
   apply PhysicalCsr.transfer.
   refine (CauseStep.commit st i bank33 _ Y (proj1 (proj1 (PhysicalPc.get _ _ H 232778 32 846 812 ltac:(vm_compute;auto)))) _ X).
   change (word st 232791 = StatusBits.reference (flag st 66481) (word old 235490) (word old 235493)).
   rewrite D. destruct (flag st 66481) eqn:J;[|apply machine_match].
   pose proof (ModeNextRef.trace _ _ _ _ L) as B. fold old st in B.
   rewrite B in J. unfold ModeNextRef.delegated,TrapLogic.mode in J. apply andb_true_iff in J as [Z _].
   apply Z.ltb_lt in Z.
   pose proof (proj1 (proj1 (PhysicalPc.get p old P 235493 2 848 852 ltac:(vm_compute;auto)))) as Low.
   destruct (Z.eq_dec (word old 235493) 2) as [->|V];[exact (supervisor_match _ 0 (or_introl eq_refl))|apply supervisor_match;lia]. }
 exact (conj W (proj1 (CsrAlias.aliases _ _ _ _ 33 49 L ltac:(left;reflexivity)) W)).
Qed.
End PipelineTrapStatus.
