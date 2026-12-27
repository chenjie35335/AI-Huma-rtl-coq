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
From Huma Require Import HumaDutArbBus HumaDutCsrNormalData HumaDutCsrNormalPort.
From Huma Require Import HumaDutCsrNormalReadDut.
Module CsrPathReadPort.
Import CsrNormalReadDut.
Import CsrNormalData.
Section Circuit.
Variables d old:State.
Hypothesis H:observed d old.
Local Notation G := (good d old 32).
Local Notation B := (PhysicalGuard.read d old).
Lemma select k n a :
  row_at cells 301 n = Some (eqn k (test (node 53425) (RV.lit 12 a))) ->
  0 <= a < 2^12 -> B k (word old 53425 =? a).
Proof.
  intros T A. apply (compute _ _ H _ _ _ _ _ _ T).
  destruct (typed _ _ H 296 938 53425 12 ltac:(vm_compute;auto)) as [R [x [W X]]].
  unfold word. rewrite X. unfold ev,test,node,RV.resize,RV.cast.
  cbn [evalExpr sfbits]. unfold rd in R. rewrite R,X.
  change (ev d old (RV.resize 1 (RV.lit 1 (Z.b2z ((x mod 2^12) =? (a mod 2^12))))) =
    value 1 (Z.b2z (x =? a))).
  rewrite (Z.mod_small _ _ W),(Z.mod_small _ _ A). destruct (x =? a);reflexivity.
Qed.
Lemma masked k n g r a e x :
  G e x -> row_at cells 301 r = Some (eqn g (test (node 53425) (RV.lit 12 a))) ->
  row_at cells 304 n = Some (assignment k 32 (VExprBinOp VBinBAnd e (mask32 g))) ->
  0<=a<2^12 ->
  G (node k) (if word old 53425 =? a then x else 0).
Proof.
  intros D R T A. pose proof (select _ _ _ R A) as X.
  destruct (word old 53425 =? a).
  - exact (CsrWrite.pass_mask _ _ H _ _ _ _ _ _ T D (CsrWrite.all_bits _ _ _ X)).
  - apply (CsrWrite.clear_mask _ _ H _ _ _ _ _ _ T D).
    unfold ev,mask32,EdgeRetire.twice,join,RV.cast,node. cbn [evalExpr].
    unfold PhysicalGuard.read in X. rewrite X. reflexivity.
Qed.
Lemma bus :
  word old 57202 = (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (if word old 53425 =? 773 then (word old 235475) else 0)
    (if word old 53425 =? 833 then (word old 235484) else 0))
    (if word old 53425 =? 834 then (word old 235485) else 0))
    (if word old 53425 =? 772 then (word old 235486) else 0))
    (if word old 53425 =? 836 then (word old 235487) else 0))
    (if word old 53425 =? 835 then (word old 235488) else 0))
    (if word old 53425 =? 832 then (word old 235489) else 0))
    (if word old 53425 =? 768 then (word old 235490) else 0))
    (if word old 53425 =? 771 then (word old 235491) else 0))
    (if word old 53425 =? 770 then (word old 235492) else 0))
    (if word old 53425 =? 321 then (word old 235476) else 0))
    (if word old 53425 =? 261 then (word old 235477) else 0))
    (if word old 53425 =? 322 then (word old 235478) else 0))
    (if word old 53425 =? 320 then (word old 235479) else 0))
    (if word old 53425 =? 323 then (word old 235480) else 0))
    (if word old 53425 =? 384 then (word old 235481) else 0))
    (if word old 53425 =? 3860 then (word old 235482) else 0))
    (if word old 53425 =? 769 then (word old 235483) else 0))
    (if word old 53425 =? 256 then (ArbBus.val old status) else 0))
    (if word old 53425 =? 260 then (word old 57209) else 0))
    (if word old 53425 =? 324 then (word old 57210) else 0)).
Proof.
  pose proof (masked 57161 339 57133 180 773 (node 235475) (word old 235475)
    (PhysicalPc.get _ _ H 235475 32 848 834 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57161.
  pose proof (masked 57162 340 57134 181 833 (node 235484) (word old 235484)
    (PhysicalPc.get _ _ H 235484 32 848 843 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57162.
  pose proof (CsrNormalReadDut.union d old H 57163 307 227 _ _ _ _ X57161 X57162 ltac:(vm_compute;reflexivity)) as X57163.
  pose proof (masked 57164 341 57135 182 834 (node 235485) (word old 235485)
    (PhysicalPc.get _ _ H 235485 32 848 844 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57164.
  pose proof (CsrNormalReadDut.union d old H 57165 312 152 _ _ _ _ X57163 X57164 ltac:(vm_compute;reflexivity)) as X57165.
  pose proof (masked 57166 342 57138 183 772 (node 235486) (word old 235486)
    (PhysicalPc.get _ _ H 235486 32 848 845 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57166.
  pose proof (CsrNormalReadDut.union d old H 57167 320 75 _ _ _ _ X57165 X57166 ltac:(vm_compute;reflexivity)) as X57167.
  pose proof (masked 57168 343 57139 184 836 (node 235487) (word old 235487)
    (PhysicalPc.get _ _ H 235487 32 848 846 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57168.
  pose proof (CsrNormalReadDut.union d old H 57169 324 64 _ _ _ _ X57167 X57168 ltac:(vm_compute;reflexivity)) as X57169.
  pose proof (masked 57170 344 57140 185 835 (node 235488) (word old 235488)
    (PhysicalPc.get _ _ H 235488 32 848 847 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57170.
  pose proof (CsrNormalReadDut.union d old H 57171 328 111 _ _ _ _ X57169 X57170 ltac:(vm_compute;reflexivity)) as X57171.
  pose proof (masked 57172 345 57141 186 832 (node 235489) (word old 235489)
    (PhysicalPc.get _ _ H 235489 32 848 848 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57172.
  pose proof (CsrNormalReadDut.union d old H 57173 333 62 _ _ _ _ X57171 X57172 ltac:(vm_compute;reflexivity)) as X57173.
  pose proof (masked 57174 346 57142 187 768 (node 235490) (word old 235490)
    (PhysicalPc.get _ _ H 235490 32 848 849 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57174.
  pose proof (CsrNormalReadDut.union d old H 57175 338 182 _ _ _ _ X57173 X57174 ltac:(vm_compute;reflexivity)) as X57175.
  pose proof (masked 57176 347 57144 188 771 (node 235491) (word old 235491)
    (PhysicalPc.get _ _ H 235491 32 848 850 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57176.
  pose proof (CsrNormalReadDut.union d old H 57177 342 300 _ _ _ _ X57175 X57176 ltac:(vm_compute;reflexivity)) as X57177.
  pose proof (masked 57178 348 57145 189 770 (node 235492) (word old 235492)
    (PhysicalPc.get _ _ H 235492 32 848 851 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57178.
  pose proof (CsrNormalReadDut.union d old H 57179 345 241 _ _ _ _ X57177 X57178 ltac:(vm_compute;reflexivity)) as X57179.
  pose proof (masked 57180 349 57146 190 321 (node 235476) (word old 235476)
    (PhysicalPc.get _ _ H 235476 32 848 835 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57180.
  pose proof (CsrNormalReadDut.union d old H 57181 348 144 _ _ _ _ X57179 X57180 ltac:(vm_compute;reflexivity)) as X57181.
  pose proof (masked 57182 350 57147 191 261 (node 235477) (word old 235477)
    (PhysicalPc.get _ _ H 235477 32 848 836 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57182.
  pose proof (CsrNormalReadDut.union d old H 57184 352 111 _ _ _ _ X57181 X57182 ltac:(vm_compute;reflexivity)) as X57184.
  pose proof (masked 57185 351 57149 192 322 (node 235478) (word old 235478)
    (PhysicalPc.get _ _ H 235478 32 848 837 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57185.
  pose proof (CsrNormalReadDut.union d old H 57186 355 254 _ _ _ _ X57184 X57185 ltac:(vm_compute;reflexivity)) as X57186.
  pose proof (masked 57187 352 57150 193 320 (node 235479) (word old 235479)
    (PhysicalPc.get _ _ H 235479 32 848 838 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57187.
  pose proof (CsrNormalReadDut.union d old H 57188 356 146 _ _ _ _ X57186 X57187 ltac:(vm_compute;reflexivity)) as X57188.
  pose proof (masked 57189 353 57151 194 323 (node 235480) (word old 235480)
    (PhysicalPc.get _ _ H 235480 32 848 839 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57189.
  pose proof (CsrNormalReadDut.union d old H 57190 357 296 _ _ _ _ X57188 X57189 ltac:(vm_compute;reflexivity)) as X57190.
  pose proof (masked 57191 354 57152 195 384 (node 235481) (word old 235481)
    (PhysicalPc.get _ _ H 235481 32 848 840 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57191.
  pose proof (CsrNormalReadDut.union d old H 57192 358 122 _ _ _ _ X57190 X57191 ltac:(vm_compute;reflexivity)) as X57192.
  pose proof (masked 57193 355 57154 196 3860 (node 235482) (word old 235482)
    (PhysicalPc.get _ _ H 235482 32 848 841 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57193.
  pose proof (CsrNormalReadDut.union d old H 57194 359 83 _ _ _ _ X57192 X57193 ltac:(vm_compute;reflexivity)) as X57194.
  pose proof (masked 57195 356 57155 197 769 (node 235483) (word old 235483)
    (PhysicalPc.get _ _ H 235483 32 848 842 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57195.
  pose proof (CsrNormalReadDut.union d old H 57196 360 81 _ _ _ _ X57194 X57195 ltac:(vm_compute;reflexivity)) as X57196.
  pose proof (masked 57197 357 57157 198 256 (ArbBus.expr status) (ArbBus.val old status)
    (ArbBus.evaluate _ _ status H ltac:(vm_compute;repeat constructor;discriminate))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57197.
  pose proof (CsrNormalReadDut.union d old H 57198 360 448 _ _ _ _ X57196 X57197 ltac:(vm_compute;reflexivity)) as X57198.
  pose proof (masked 57199 358 57158 199 260 (node 57209) (word old 57209)
    (PhysicalPc.get _ _ H 57209 32 8 916 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57199.
  pose proof (CsrNormalReadDut.union d old H 57200 365 108 _ _ _ _ X57198 X57199 ltac:(vm_compute;reflexivity)) as X57200.
  pose proof (masked 57201 359 57159 200 324 (node 57210) (word old 57210)
    (PhysicalPc.get _ _ H 57210 32 8 917 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57201.
  pose proof (CsrNormalReadDut.union d old H 57202 378 18 _ _ _ _ X57200 X57201 ltac:(vm_compute;reflexivity)) as X57202.
  exact (CsrWrite.same _ _ _ _ X57202).
Qed.
End Circuit.
End CsrPathReadPort.
