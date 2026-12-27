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
From Huma Require Import HumaDutModeNextFault HumaDutModePolicy.
Module ModeNextLegal.
Definition encoding (m : bool) := if m then 0x30200073 else 0x10200073.
Definition denied st (m : bool) := if m then negb (flag st 74209) else flag st 73420.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma ite k p n a b c x y z :
  row_at cells p n = Some (eqn k (VExprCond (node a) b c)) ->
  B a x -> ev d st b = value 1 (Z.b2z y) -> ev d st c = value 1 (Z.b2z z) ->
  B k (if x then y else z).
Proof.
  intros T X Y Z0. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. fold (ev d st). rewrite Y,Z0.
  unfold ev,node. cbn [evalExpr]. unfold PhysicalGuard.read in X. rewrite X.
  destruct x,y,z;reflexivity.
Qed.
Lemma skip k p n a b c q r x :
  row_at cells p n = Some (eqn k (VExprCond (node a) (node b) (node c))) ->
  located q r b 1 -> B a false -> B c x -> B k x.
Proof.
  intros T L X Y. exact (ite _ _ _ _ _ _ false _ _ T X (tap_bit _ _ H _ _ _ L) Y).
Qed.
Lemma sfence m :
  word st 209152 = encoding m -> B 209449 false.
Proof.
  intro Inst.
  pose proof (PhysicalPc.get _ _ H 209152 32 197 62 ltac:(vm_compute;auto)) as [_ X].
  rewrite Inst in X.
  apply (compute _ _ H 209449 1 198 117 (test (RV.lit 32 301990003)
    (join 32 25 (tap_expr 7 (Tap 209152 32 (Some 25) 197 62))
      (join 25 15 (RV.lit 10 0) (low 209152 15)))) 0 ltac:(vm_compute;reflexivity)).
  unfold ev,test,join,tap_expr,low,node,RV.resize,RV.cast. cbn [key offset evalExpr sfbits].
  unfold rd in X. rewrite X. destruct m;reflexivity.
Qed.
Lemma check m : word st 209152 = encoding m -> B 223583 (denied st m).
Proof.
  intro Inst. destruct (PhysicalPc.get _ _ H 209152 32 197 62 ltac:(vm_compute;auto)) as [D X].
  pose proof (SeqDecode.match32 _ _ H 209471 198 119 2065694835 (node 209152) _
    ltac:(vm_compute;reflexivity) X ltac:(lia) D) as Y.
  pose proof (SeqDecode.match32 _ _ H 209472 198 120 0x30200073 (node 209152) _
    ltac:(vm_compute;reflexivity) X ltac:(lia) D) as M.
  pose proof (SeqDecode.match32 _ _ H 209487 198 121 0x10200073 (node 209152) _
    ltac:(vm_compute;reflexivity) X ltac:(lia) D) as S.
  pose proof (tap_bit _ _ H 74209 11 65 ltac:(vm_compute;auto)) as A.
  pose proof (tap_bit _ _ H 73420 94 948 ltac:(vm_compute;auto)) as T.
  pose proof (gate_and _ _ H 223514 217 146 209487 73420 _ _ ltac:(vm_compute;reflexivity) S T) as E.
  pose proof (ite 223532 221 666 74209 (node 223514) (RV.lit 1 1)
    _ _ true ltac:(vm_compute;reflexivity) A E eq_refl) as F.
  pose proof (ite 223544 246 100 209472 (node 223532) (node 223514)
    _ _ _ ltac:(vm_compute;reflexivity) M F E) as P.
  pose proof (gate_or _ _ H 223583 247 366 209471 223544 _ _ ltac:(vm_compute;reflexivity) Y P) as Q.
  rewrite Inst in Q. revert Q. destruct m;unfold denied; destruct (flag st 74209);auto.
Qed.
Lemma qualifiers m : word st 209152 = encoding m -> B 224016 (denied st m).
Proof.
  intro Inst. pose proof (check m Inst) as X223583.
  pose proof (sfence m Inst) as X209449.
  destruct (PhysicalPc.get _ _ H 209152 32 197 62 ltac:(vm_compute;auto)) as [D X].
  assert (X209462 : B 209462 false).
  { pose proof (SeqDecode.match32 _ _ H 209462 198 118 273678451 (node 209152) _
      ltac:(vm_compute;reflexivity) X ltac:(lia) D) as U.
    rewrite Inst in U. destruct m;exact U. }
  assert (V : decode st mod 2^32 = 115).
  { rewrite LoadHistory.canonical,Inst. destruct m;reflexivity. }
  pose proof (skip 223587 251 344 209462 223569 223583 250 397 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209462 X223583) as X223587.
  pose proof (skip 223614 267 721 209449 223601 223587 266 179 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209449 X223587) as X223614.
  assert (X209438 : B 209438 false).
  { pose proof (decode_eq _ _ H 209438 198 116 4211 ltac:(vm_compute;reflexivity) ltac:(lia)) as U.
    unfold hit in U. rewrite V in U. exact U. }
  pose proof (skip 223662 820 198 209438 223648 223614 820 47 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209438 X223614) as X223662.
  assert (X209427 : B 209427 false).
  { pose proof (decode_eq _ _ H 209427 198 115 8307 ltac:(vm_compute;reflexivity) ltac:(lia)) as U.
    unfold hit in U. rewrite V in U. exact U. }
  pose proof (skip 223725 821 148 209427 223711 223662 821 63 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209427 X223662) as X223725.
  assert (X209426 : B 209426 false).
  { pose proof (decode_eq _ _ H 209426 198 114 12403 ltac:(vm_compute;reflexivity) ltac:(lia)) as U.
    unfold hit in U. rewrite V in U. exact U. }
  pose proof (skip 223805 821 608 209426 223787 223725 821 498 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209426 X223725) as X223805.
  assert (X209413 : B 209413 false).
  { pose proof (decode_eq _ _ H 209413 198 113 20595 ltac:(vm_compute;reflexivity) ltac:(lia)) as U.
    unfold hit in U. rewrite V in U. exact U. }
  pose proof (skip 223863 822 37 209413 223850 223805 821 939 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209413 X223805) as X223863.
  assert (X209404 : B 209404 false).
  { pose proof (decode_eq _ _ H 209404 198 112 24691 ltac:(vm_compute;reflexivity) ltac:(lia)) as U.
    unfold hit in U. rewrite V in U. exact U. }
  pose proof (skip 223932 823 198 209404 223919 223863 823 22 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209404 X223863) as X223932.
  assert (X209402 : B 209402 false).
  { pose proof (decode_eq _ _ H 209402 198 111 28787 ltac:(vm_compute;reflexivity) ltac:(lia)) as U.
    unfold hit in U. rewrite V in U. exact U. }
  pose proof (skip 224016 824 15 209402 224000 223932 823 902 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209402 X223932) as X224016.
  exact X224016.
Qed.
Lemma legal m : PhysicalGuard.active st -> word st 208728 = 0 ->
  word st 99521 = 0 -> word st 209152 = encoding m -> denied st m = false.
Proof.
  intros A I N X. pose proof (qualifiers _ X) as Y.
  pose proof (NpcFetch.normal_fetch d st H A I N) as R.
  assert (P : B 209125 true) by
    exact (eq_trans (proj2 (PhysicalPc.get _ _ H 209125 1 191 81 ltac:(vm_compute;auto)))
        (f_equal (value 1) R)).
  assert (Q : B 104581 true) by exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) (proj1 A)).
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as U.
  unfold flag in U. rewrite I in U. change (B 208728 false) in U.
  pose proof (tap_bit _ _ H 216371 436 942 ltac:(vm_compute;auto)) as D.
  pose proof (gate_and _ _ H 224027 824 160 209125 224016 _ _ ltac:(vm_compute;reflexivity) P Y) as D1.
  pose proof (gate_or _ _ H 224041 824 305 216371 224027 _ _ ltac:(vm_compute;reflexivity) D D1) as D2.
  pose proof (gate_and _ _ H 224056 824 450 104581 224041 _ _ ltac:(vm_compute;reflexivity) Q D2) as D3.
  pose proof (gate_drop _ _ H 224069 824 595 208728 224056 _ _ ltac:(vm_compute;reflexivity) U D3) as D4.
  pose proof (ReadRoute.bit_value _ _ _ _ D4) as J. unfold flag at 1 in J.
  rewrite (ModeNextFault.no_illegal d st H N) in J.
  destruct (denied st m), (flag st 216371);first[reflexivity|discriminate J].
Qed.
End Logic.
End ModeNextLegal.
