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
From Huma Require Import HumaDutGrant HumaDutTransactions HumaDutPc HumaDutModeDut HumaDutCsrCause.
Import Transactions.
From Huma Require Import HumaDutCsrNormalStep HumaDutCsrNormalDut HumaDutCsrNormalAlias
  HumaDutCsrNormalInject HumaDutCsrNormalMasks HumaDutModeEvent HumaDutSeqDecode
  HumaDutStatusRef HumaDutStatusBits.
From Huma Require Import HumaDutCsrNormalStatus.
Module CsrNormalFinal.
Definition ret old := ModeEvent.mret old || ModeEvent.sret old.
Definition hit old := CsrNormalInject.writes old 0x300 0x100.
Definition update old :=
  if hit old then word old 57382 else if ret old then word old 57131 else word old 235490.
Section Circuit.
Variables d old:State.
Hypothesis H:observed d old.
Lemma control : LdEnable.trap old = false -> PhysicalGuard.read d old 57123 (ret old).
Proof.
  intro T.
  destruct (CsrNormalDut.controls d old H T) as [M S].
  destruct (ModeDut.controls d old H) as [Q [X Y]].
  pose proof (ReadRoute.bit_value _ _ _ _ M) as A.
  pose proof (ReadRoute.bit_value _ _ _ _ S) as B.
  pose proof (ReadRoute.bit_value _ _ _ _ Q) as C.
  rewrite A,B,andb_true_r in C.
  pose proof (ReadRoute.bit_value _ _ _ _ (gate_or _ _ H 57100 346 62 57020 57029 _ _
    ltac:(vm_compute;reflexivity) M (tap_bit d old H 57029 339 166 ltac:(vm_compute;auto)))) as W.
  rewrite <- C in W.
  destruct (ModeEvent.normal d old H T) as [P R].
  rewrite W,P,andb_true_r in X. rewrite W,P,R,andb_true_r in Y.
  pose proof (gate_or d old H 57121 352 191 57020 57099 _ _ ltac:(vm_compute;reflexivity) M S) as G.
  pose proof (gate_or d old H 57123 356 162 57122 57105 _ _ ltac:(vm_compute;reflexivity)
    (gate_or d old H 57122 355 274 57121 57101 _ _ ltac:(vm_compute;reflexivity) G X) Y) as Z0.
  unfold ret. destruct (ModeEvent.mret old),(ModeEvent.sret old);exact Z0.
Qed.
Lemma captured st : DutEdge.updates d old st -> LdEnable.trap old = false ->
  word st 232778 = word old 235490 /\ word st 232791 = update old.
Proof.
  intros U T.
  pose proof (gate_or d old H 57375 309 62 57281 57304 _ _ ltac:(vm_compute;reflexivity)
    (CsrNormalInject.gate d old H 57281 239 57280 942 0x300 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia))
    (CsrNormalInject.gate d old H 57304 250 57303 953 0x100 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia))) as G.
  pose proof (PhysicalPc.get _ _ H 235490 32 848 849 ltac:(vm_compute;auto)) as Q.
  pose proof (LoadLogic.mux d old H 323634 358 135 32 57123 (node 57131) (node 235490) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) (control T)
    (PhysicalPc.get _ _ H 57131 32 357 306 ltac:(vm_compute;auto)) Q) as A.
  pose proof (LoadLogic.mux d old H 323633 359 94 32 57375 (node 57382) (node 323634) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) G (PhysicalPc.get _ _ H 57382 32 325 175 ltac:(vm_compute;auto)) A) as V.
  split.
  - exact (CsrReadonly.sample d old H st 232778 32 235490 846 812 848 849 _ U
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Q).
  - exact (CsrReadonly.sample d old H st 232791 32 323633 846 825 359 94 _ U
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) V).
Qed.
End Circuit.
Definition expect old st i := if terminal st i then update old else word old 235490.
Definition sensitive old st i :=
  (terminal st i && (hit old || ret old)) ||
  (flag st 209125 && (BankRef.asserted st || (0x30200073 =? word st 209152)
    || (0x10200073 =? word st 209152))).
Definition check33 old st i :=
  sensitive old st i = true -> expect old st i = CsrNormalStatus.result st.
Lemma resolve old st i : word st 232778 = word old 235490 ->
  check33 old st i -> expect old st i = CsrNormalStatus.result st.
Proof.
  intros R U. destruct (sensitive old st i) eqn:X;[exact (U X)|].
  unfold sensitive in X. apply orb_false_iff in X as [D E].
  transitivity (word old 235490).
  - unfold expect,update. destruct (terminal st i);[|reflexivity].
    change (hit old || ret old = false) in D. apply orb_false_iff in D as [F G]. now rewrite F,G.
  - unfold CsrNormalStatus.result,CsrNormalStatus.candidate,CsrNormalStatus.restore.
    rewrite R. destruct (flag st 209125);[|reflexivity].
    rewrite andb_true_l in E. unfold BankRef.asserted in E. rewrite !orb_false_iff in E.
    destruct E as [[[[[[[A B] C] D0] F] G] I] J]. now rewrite A,B,C,D0,F,G,I,J.
Qed.
Theorem status start env snapshots k :
  DutTrace.legal start env snapshots (S k) ->
  let old := fst (snapshots k) in let st := fst (snapshots (S k)) in
  let i := Slots.slot (env (S k)) in
  PhysicalGuard.active st -> CsrIrq.arbitration old st -> LdEnable.trap old = false ->
  check33 old st i -> transition st i bank33.
Proof.
  intros L old st i A C T U.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [P V]].
  destruct (captured p old P st V T) as [R B].
  destruct (CsrNormal.selectors d st old H A C T) as [NoI NoT].
  apply (BankStep.transfer d st i _ 33 H pin33 eq_refl).
  change (DutTrace.signal st 100484 32 (if terminal st i then word st 232791 else word st 232778)).
  rewrite B,R. change (DutTrace.signal st 100484 32 (expect old st i)).
  rewrite (resolve _ _ _ R U). exact (CsrNormalStatus.reference d st H A NoI NoT).
Qed.
Definition requirement pins old st i n f :=
  if Nat.eqb n 33 && negb (LdEnable.trap old) then check33 old st i
  else CsrNormalMasks.requirement pins old st i n f.
Theorem reduce start env snapshots k n f :
  DutTrace.legal start env snapshots (S k) ->
  let old := fst (snapshots k) in let st := fst (snapshots (S k)) in
  let i := Slots.slot (env (S k)) in
  PhysicalGuard.active st -> CsrIrq.arbitration old st ->
  registered n = Some f -> requirement (env k) old st i n f -> transition st i f.
Proof.
  intros L old st i A C R U. unfold requirement in U.
  destruct (Nat.eqb n 33 && negb (LdEnable.trap old)) eqn:X.
  - apply andb_true_iff in X as [N T]. apply Nat.eqb_eq in N. subst n.
    apply negb_true_iff in T. change (Some bank33 = Some f) in R. inversion R;subst f.
    exact (status _ _ _ _ L A C T U).
  - exact (CsrNormalMasks.reduce _ _ _ _ n f L A C R U).
Qed.
End CsrNormalFinal.
