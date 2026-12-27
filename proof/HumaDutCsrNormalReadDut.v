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
Module CsrNormalReadDut.
Import CsrNormalData.
Definition part i n := ArbBus.Wire n (Tap 235490 32 (Some i) 848 849).
Definition status := let cat := ArbBus.Cat in let z := ArbBus.Zero in
  cat (cat (part 31 1) (cat (z 11) (part 18 2)))
      (cat (cat (cat (z 1) (part 13 4)) (cat (z 4) (part 8 1)))
           (cat (cat (z 2) (part 4 2)) (cat (z 2) (part 0 2)))).
Section Circuit.
Variables d old:State.
Hypothesis H:observed d old.
Local Notation G := (good d old 32).
Lemma masked k n g r a e x :
  G e x -> row_at cells 8 r = Some (eqn g (test (node 235494) (RV.lit 12 a))) ->
  row_at cells 32 n = Some (assignment k 32 (VExprBinOp VBinBAnd e (mask32 g))) ->
  0<=a<2^12 ->
  G (node k) (if word old 235494 =? a then x else 0).
Proof.
  intros D R T A. pose proof (CsrReadonly.select _ _ H _ _ _ R A) as X.
  destruct (word old 235494 =? a).
  - exact (CsrWrite.pass_mask _ _ H _ _ _ _ _ _ T D (CsrWrite.all_bits _ _ _ X)).
  - apply (CsrWrite.clear_mask _ _ H _ _ _ _ _ _ T D).
    unfold ev,mask32,EdgeRetire.twice,join,RV.cast,node. cbn [evalExpr].
    unfold PhysicalGuard.read in X. rewrite X. reflexivity.
Qed.
Lemma union k p n a b x y :
  G (node a) x -> G (node b) y ->
  row_at cells p n = Some (assignment k 32 (VExprBinOp VBinBOr (node a) (node b))) ->
  G (node k) (Z.lor x y).
Proof.
  intros X Y T. exact (wiring32 _ _ H _ _ _ _ _ (set_bits _ _ _ _ _ _ X Y) T).
Qed.
Lemma bus :
  CsrNormalPort.read_csr old = (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (if word old 235494 =? 773 then (word old 235475) else 0)
    (if word old 235494 =? 833 then (word old 235484) else 0))
    (if word old 235494 =? 834 then (word old 235485) else 0))
    (if word old 235494 =? 772 then (word old 235486) else 0))
    (if word old 235494 =? 836 then (word old 235487) else 0))
    (if word old 235494 =? 835 then (word old 235488) else 0))
    (if word old 235494 =? 832 then (word old 235489) else 0))
    (if word old 235494 =? 768 then (word old 235490) else 0))
    (if word old 235494 =? 771 then (word old 235491) else 0))
    (if word old 235494 =? 770 then (word old 235492) else 0))
    (if word old 235494 =? 321 then (word old 235476) else 0))
    (if word old 235494 =? 261 then (word old 235477) else 0))
    (if word old 235494 =? 322 then (word old 235478) else 0))
    (if word old 235494 =? 320 then (word old 235479) else 0))
    (if word old 235494 =? 323 then (word old 235480) else 0))
    (if word old 235494 =? 384 then (word old 235481) else 0))
    (if word old 235494 =? 3860 then (word old 235482) else 0))
    (if word old 235494 =? 769 then (word old 235483) else 0))
    (if word old 235494 =? 256 then (ArbBus.val old status) else 0))
    (if word old 235494 =? 260 then (word old 57209) else 0))
    (if word old 235494 =? 324 then (word old 57210) else 0)).
Proof.
  pose proof (masked 57211 445 57265 935 773 (node 235475) (word old 235475)
    (PhysicalPc.get _ _ H 235475 32 848 834 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57211.
  pose proof (masked 57212 446 57267 936 833 (node 235484) (word old 235484)
    (PhysicalPc.get _ _ H 235484 32 848 843 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57212.
  pose proof (union 57213 94 729 _ _ _ _ X57211 X57212 ltac:(vm_compute;reflexivity)) as X57213.
  pose proof (masked 57214 447 57269 937 834 (node 235485) (word old 235485)
    (PhysicalPc.get _ _ H 235485 32 848 844 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57214.
  pose proof (union 57215 104 634 _ _ _ _ X57213 X57214 ltac:(vm_compute;reflexivity)) as X57215.
  pose proof (masked 57217 448 57272 938 772 (node 235486) (word old 235486)
    (PhysicalPc.get _ _ H 235486 32 848 845 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57217.
  pose proof (union 57218 108 90 _ _ _ _ X57215 X57217 ltac:(vm_compute;reflexivity)) as X57218.
  pose proof (masked 57219 449 57274 939 836 (node 235487) (word old 235487)
    (PhysicalPc.get _ _ H 235487 32 848 846 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57219.
  pose proof (union 57220 114 777 _ _ _ _ X57218 X57219 ltac:(vm_compute;reflexivity)) as X57220.
  pose proof (masked 57221 450 57276 940 835 (node 235488) (word old 235488)
    (PhysicalPc.get _ _ H 235488 32 848 847 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57221.
  pose proof (union 57222 118 383 _ _ _ _ X57220 X57221 ltac:(vm_compute;reflexivity)) as X57222.
  pose proof (masked 57223 451 57278 941 832 (node 235489) (word old 235489)
    (PhysicalPc.get _ _ H 235489 32 848 848 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57223.
  pose proof (union 57224 121 367 _ _ _ _ X57222 X57223 ltac:(vm_compute;reflexivity)) as X57224.
  pose proof (masked 57225 452 57280 942 768 (node 235490) (word old 235490)
    (PhysicalPc.get _ _ H 235490 32 848 849 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57225.
  pose proof (union 57226 124 167 _ _ _ _ X57224 X57225 ltac:(vm_compute;reflexivity)) as X57226.
  pose proof (masked 57227 453 57282 943 771 (node 235491) (word old 235491)
    (PhysicalPc.get _ _ H 235491 32 848 850 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57227.
  pose proof (union 57228 129 688 _ _ _ _ X57226 X57227 ltac:(vm_compute;reflexivity)) as X57228.
  pose proof (masked 57229 454 57284 944 770 (node 235492) (word old 235492)
    (PhysicalPc.get _ _ H 235492 32 848 851 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57229.
  pose proof (union 57230 130 1120 _ _ _ _ X57228 X57229 ltac:(vm_compute;reflexivity)) as X57230.
  pose proof (masked 57231 455 57286 945 321 (node 235476) (word old 235476)
    (PhysicalPc.get _ _ H 235476 32 848 835 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57231.
  pose proof (union 57232 133 383 _ _ _ _ X57230 X57231 ltac:(vm_compute;reflexivity)) as X57232.
  pose proof (masked 57233 456 57288 946 261 (node 235477) (word old 235477)
    (PhysicalPc.get _ _ H 235477 32 848 836 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57233.
  pose proof (union 57234 156 65 _ _ _ _ X57232 X57233 ltac:(vm_compute;reflexivity)) as X57234.
  pose proof (masked 57235 457 57290 947 322 (node 235478) (word old 235478)
    (PhysicalPc.get _ _ H 235478 32 848 837 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57235.
  pose proof (union 57236 157 120 _ _ _ _ X57234 X57235 ltac:(vm_compute;reflexivity)) as X57236.
  pose proof (masked 57237 458 57293 948 320 (node 235479) (word old 235479)
    (PhysicalPc.get _ _ H 235479 32 848 838 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57237.
  pose proof (union 57238 160 230 _ _ _ _ X57236 X57237 ltac:(vm_compute;reflexivity)) as X57238.
  pose proof (masked 57239 459 57295 949 323 (node 235480) (word old 235480)
    (PhysicalPc.get _ _ H 235480 32 848 839 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57239.
  pose proof (union 57240 161 353 _ _ _ _ X57238 X57239 ltac:(vm_compute;reflexivity)) as X57240.
  pose proof (masked 57241 460 57297 950 384 (node 235481) (word old 235481)
    (PhysicalPc.get _ _ H 235481 32 848 840 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57241.
  pose proof (union 57242 162 281 _ _ _ _ X57240 X57241 ltac:(vm_compute;reflexivity)) as X57242.
  pose proof (masked 57243 461 57299 951 3860 (node 235482) (word old 235482)
    (PhysicalPc.get _ _ H 235482 32 848 841 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57243.
  pose proof (union 57244 163 382 _ _ _ _ X57242 X57243 ltac:(vm_compute;reflexivity)) as X57244.
  pose proof (masked 57245 462 57301 952 769 (node 235483) (word old 235483)
    (PhysicalPc.get _ _ H 235483 32 848 842 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57245.
  pose proof (union 57246 190 13 _ _ _ _ X57244 X57245 ltac:(vm_compute;reflexivity)) as X57246.
  pose proof (masked 57248 463 57303 953 256 (ArbBus.expr status) (ArbBus.val old status)
    (ArbBus.evaluate _ _ status H ltac:(vm_compute;repeat constructor;discriminate))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57248.
  pose proof (union 57249 190 925 _ _ _ _ X57246 X57248 ltac:(vm_compute;reflexivity)) as X57249.
  pose proof (masked 57250 464 57305 954 260 (node 57209) (word old 57209)
    (PhysicalPc.get _ _ H 57209 32 8 916 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57250.
  pose proof (union 57251 193 217 _ _ _ _ X57249 X57250 ltac:(vm_compute;reflexivity)) as X57251.
  pose proof (masked 57252 465 57307 955 324 (node 57210) (word old 57210)
    (PhysicalPc.get _ _ H 57210 32 8 917 ltac:(vm_compute;auto))
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X57252.
  pose proof (union 57253 195 276 _ _ _ _ X57251 X57252 ltac:(vm_compute;reflexivity)) as X57253.
  exact (CsrWrite.same _ _ _ _ X57253).
Qed.
End Circuit.
End CsrNormalReadDut.
