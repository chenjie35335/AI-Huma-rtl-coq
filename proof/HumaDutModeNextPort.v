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
From Huma Require Import HumaDutPc HumaDutInput HumaDutSeqDecode.
From Huma Require Import HumaDutModeDut HumaDutModeTrace HumaDutModeRef HumaDutModeEvent
  HumaDutFetchLine HumaDutNpcFetch HumaDutPriority HumaDutLdStep.
Import ModeDut ModeEvent.
From Huma Require Import HumaDutModeStep.
From Huma Require Import HumaDutModePolicy HumaDutModeNext HumaDutModeNextFlush HumaDutModeNextTrap HumaDutNpcRob.
Module ModeNextPort.
Theorem synchronous start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  PhysicalGuard.active st -> CsrIrq.arbitration old st ->
  CsrIrq.taken old = false -> CsrIrq.synchronous old = true ->
  TrapAgreement.mismatch old = false ->
  (passes st 27 <-> ModeNextTrap.aligned old st).
Proof.
  intros L old st A [D B] I S N.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [u O].
  destruct (Slots.on_trace _ _ _ _ L) as [Bound R].
  set (i := Slots.slot (env (Datatypes.S j))) in *.
  assert (T : LdEnable.trap old = true) by (unfold LdEnable.trap;now rewrite I,S).
  pose proof (ModeEvent.last _ _ _ _ i L Bound (ModeEvent.flush _ _ O T)) as Last.
  pose proof (CsrPrecise.exact_value d st H 27 bank27 _ A ltac:(lia) pin27 Bound (R _ (proj1 pin27))) as V.
  fold st in Last. unfold sampled in V. rewrite Last in V.
  change (passes st 27 <-> word st 232789 = word st 100464) in V.
  destruct (ModeTrace.captured _ _ _ _ L) as [_ [P _]]. fold st old in P.
  rewrite (dispatch _ old O N) in P. unfold next in P. rewrite T in P.
  pose proof (ModeRef.decode d st H A) as X. unfold ModeRef.result in X.
  rewrite (LdStep.irq d st H A), <- D, I, <- (B I), S in X.
  pose proof (ModeNextTrap.exact _ _ _ _ i L I S N) as E. fold st old in E.
  rewrite V,P, <- E. unfold ModePolicy.route. rewrite I,S.
  assert (K : word st 100464 = (if flag st 66481 then 1 else 3)) by (unfold word at 1;now rewrite (proj2 X)).
  rewrite K. destruct (flag old 57020),(flag st 66481);intuition discriminate.
Qed.
Corollary machine_fault start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  PhysicalGuard.active st -> CsrIrq.arbitration old st ->
  CsrIrq.taken old = false -> CsrIrq.synchronous old = true ->
  TrapAgreement.mismatch old = false ->
  TrapLogic.mode old = 3 -> ModeNextTrap.bypass (word old 89888) = true ->
  TrapCases.fired (word old 235492) (ModeNextTrap.cause old) = true ->
  ~ passes st 27.
Proof.
  intros L old st A D I S N M B F X.
  pose proof (proj1 (synchronous _ _ _ _ L A D I S N) X) as E.
  fold old st in E. unfold ModeNextTrap.aligned in E. rewrite M in E.
  specialize (E B). congruence.
Qed.

Theorem parallel start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  CsrIrq.arbitration old st ->
  (i <> 0%nat \/ terminal st i = false) ->
  FetchLine.instruction old i <> 0x30200073 ->
  FetchLine.instruction old i <> 0x10200073 ->
  passes st 27.
Proof.
  intros L old st i D K M S.
  apply (PhysicalEvent.when_active _ _ _ _ 27%nat L ltac:(lia)). intro A.
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [u O].
  pose proof (proj2 (proj2 (proj1 (EdgeRetire.active_iff _ _ _ _ L) A))) as V.
  pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as Bound. fold old i in V,Bound,O.
  assert (F : flag old 89879 = false).
  { destruct (flag old 89879) eqn:F;[|reflexivity].
    destruct K as [K|K].
    - apply Z.eqb_eq in F. unfold EdgeRetire.rob_valid in V.
      rewrite (NpcRob.flush_mask _ _ O ltac:(lia)) in V.
      destruct i; [contradiction|]. do 7 (destruct i; [discriminate V|]). lia.
    - pose proof (ModeEvent.last _ _ _ _ i L Bound F) as T. fold st in T. congruence. }
  assert (N : TrapAgreement.mismatch old = false).
  { unfold TrapAgreement.mismatch, TrapCases.conflict. now rewrite F,andb_false_r. }
  assert (T : LdEnable.trap old = false).
  { destruct (LdEnable.trap old) eqn:Z;[rewrite (ModeEvent.flush _ _ O Z) in F; discriminate|reflexivity]. }
  unfold LdEnable.trap in T. apply orb_false_iff in T as [I E].
  assert (X : ModeNext.returns old i).
  { pose proof (ModeNextFlush.flush _ _ O i V) as G.
    unfold ModeNext.returns. split; split;intro U;try contradiction.
    - rewrite (G (or_introl U)) in F. discriminate.
    - rewrite (G (or_intror U)) in F. discriminate. }
  pose proof (proj2 (ModeNext.normal _ _ _ _ L A D I E) X) as R.
  pose proof (ModeStep.transition27 _ _ _ _ L A D N (ModePolicy.reduce _ _ _ _ i L R)) as U.
  exact (CsrRoute.on_trace _ _ _ _ _ _ L pin27 ltac:(lia) (PhysicalCsr.transfer _ _ _ U)).
Qed.
End ModeNextPort.
