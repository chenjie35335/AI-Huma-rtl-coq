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
From Huma Require Import HumaDutCsrNormalRef.
From Huma Require Import HumaDutCsrNormalCheck.
Module CsrNormalPins.
Definition pages (ids:list pin) :=
 let ps:=map pg ids in
 map (fun i=>existsb (Nat.eqb i) ps) (seq 0 (S (fold_right Nat.max O ps))).
Definition value_of st c :=
  let x := candidate st (operands c) in
  if enabled st (addr c) then CsrNormalRef.trim (addr c =? 0x141) x
  else word st (pre (cs c)).
Definition reference c := forall d st, observed d st -> PhysicalGuard.active st ->
  flag st 208728 = false -> flag st 99521 = false ->
  good d st 32 (node (spec (cs c))) (value_of st c).
Lemma checked c ids :
  0 <= addr c < 2^12 ->
  (exists p n, located p n (pre (cs c)) 32) ->
  (forall i, (i<6)%nat -> CsrNormalRef.operand_valid (addr c =? 0x141) (atp (operands c) i)) ->
  CsrNormalRef.cone (addr c =? 0x141) (addr c) (pre (cs c)) ids (operands c) ->
  id (atp ids 32) = spec (cs c) -> reference c.
Proof.
  intros A Q V T N d st H Act I F. rewrite <- N.
  exact (CsrNormalRef.run _ _ H _ _ _ _ _ Act I F A (read_word _ _ H _ _ Q) V T).
Qed.
Definition csr39 := Entry 0x341 bank39
  [(P 73671 826 314); (P 73646 826 443); (P 73621 826 571); (P 73596 431 446); (P 73571 820 508); (P 73545 820 497)] 323818.
Definition path39 := [
  (P 73990 491 96); (P 73676 826 454); (P 73685 826 592); (P 73698 826 712);
  (P 73711 826 822); (P 73733 827 121); (P 73746 827 263); (P 73759 827 402);
  (P 73772 827 540); (P 73785 827 644); (P 73803 827 747); (P 73816 827 850);
  (P 73829 827 953); (P 73842 828 16); (P 73855 828 120); (P 73876 828 224);
  (P 73889 828 327); (P 73906 828 431); (P 73917 828 536); (P 73922 828 646);
  (P 73937 828 755); (P 73950 828 866); (P 73963 829 275); (P 73977 829 851);
  (P 73995 830 326); (P 74008 830 806); (P 74029 831 87); (P 74047 831 363);
  (P 74060 832 143); (P 74073 832 281); (P 74107 836 196); (P 74120 836 693);
  (P 100542 837 282); (P 74086 835 672); (P 224461 160 27)].
Lemma ref39 : reference csr39.
Proof.
  apply (checked _ path39).
  - cbv [addr csr39]. lia.
  - exists 846%nat, 804%nat. vm_compute;auto.
  - intros [|[|[|[|[|[|i]]]]]] B;try lia;vm_compute;intuition discriminate.
  - apply (CsrNormalCheck.correct (pages path39)). vm_compute. reflexivity.
  - reflexivity.
Qed.

Definition csr40 := Entry 0x342 bank40
  [(P 215200 826 228); (P 72787 826 312); (P 72736 826 441); imm; (P 72652 820 347); (P 72602 820 346)] 323818.
Definition path40 := [
  (P 82072 491 105); (P 81771 826 322); (P 81784 826 468); (P 81795 826 599);
  (P 81798 826 719); (P 81815 826 829); (P 81828 827 127); (P 81841 827 269);
  (P 81855 827 408); (P 81868 827 545); (P 81885 827 649); (P 81898 827 752);
  (P 81911 827 855); (P 81925 827 958); (P 81938 828 21); (P 81959 828 125);
  (P 81972 828 229); (P 81989 828 332); (P 82002 828 436); (P 82023 828 541);
  (P 82036 828 651); (P 82039 828 760); (P 82044 828 871); (P 82059 829 280);
  (P 82077 829 856); (P 82090 830 331); (P 82112 830 811); (P 82129 831 92);
  (P 82142 831 368); (P 82155 832 148); (P 82202 836 198); (P 82215 836 695);
  (P 100543 837 284); (P 82181 835 679); (P 224458 160 26)].
Lemma ref40 : reference csr40.
Proof.
  apply (checked _ path40).
  - cbv [addr csr40]. lia.
  - exists 846%nat, 802%nat. vm_compute;auto.
  - intros [|[|[|[|[|[|i]]]]]] B;try lia;vm_compute;intuition discriminate.
  - apply (CsrNormalCheck.correct (pages path40)). vm_compute. reflexivity.
  - reflexivity.
Qed.

Definition csr41 := Entry 0x343 bank41
  [(P 215200 826 228); (P 72787 826 312); (P 72736 826 441); imm; (P 72652 820 347); (P 72602 820 346)] 323818.
Definition path41 := [
  (P 83330 491 106); (P 83015 826 325); (P 83030 826 471); (P 83043 826 601);
  (P 83056 826 721); (P 83073 826 831); (P 83086 827 129); (P 83099 827 271);
  (P 83112 827 410); (P 83125 827 547); (P 83147 827 651); (P 83160 827 754);
  (P 83173 827 857); (P 83186 827 960); (P 83200 828 23); (P 83217 828 127);
  (P 83230 828 231); (P 83251 828 334); (P 83254 828 438); (P 83265 828 543);
  (P 83278 828 653); (P 83291 828 762); (P 83304 828 873); (P 83317 829 282);
  (P 83339 829 858); (P 83352 830 333); (P 83369 830 813); (P 83391 831 94);
  (P 83404 831 370); (P 83417 832 150); (P 83933 839 37); (P 83947 840 36);
  (P 100551 840 203); (P 83916 838 325); (P 224468 160 28)].
Lemma ref41 : reference csr41.
Proof.
  apply (checked _ path41).
  - cbv [addr csr41]. lia.
  - exists 846%nat, 813%nat. vm_compute;auto.
  - intros [|[|[|[|[|[|i]]]]]] B;try lia;vm_compute;intuition discriminate.
  - apply (CsrNormalCheck.correct (pages path41)). vm_compute. reflexivity.
  - reflexivity.
Qed.

Definition csr45 := Entry 0x142 bank45
  [(P 215200 826 228); (P 72787 826 312); (P 72736 826 441); imm; (P 72652 820 347); (P 72602 820 346)] 323818.
Definition path45 := [
  (P 89322 491 119); (P 89009 826 338); (P 89022 826 484); (P 89035 826 614);
  (P 89048 826 734); (P 89065 826 844); (P 89078 827 142); (P 89091 827 284);
  (P 89104 827 423); (P 89115 827 560); (P 89120 827 664); (P 89135 827 767);
  (P 89148 827 870); (P 89161 827 973); (P 89175 828 36); (P 89192 828 140);
  (P 89205 828 244); (P 89226 828 347); (P 89240 828 451); (P 89257 828 556);
  (P 89270 828 666); (P 89283 828 775); (P 89296 828 886); (P 89309 829 295);
  (P 89331 829 871); (P 89344 830 346); (P 89359 830 826); (P 89364 831 107);
  (P 89379 831 383); (P 89392 832 163); (P 89423 836 199); (P 89436 836 696);
  (P 100656 837 285); (P 89405 835 681); (P 224451 160 20)].
Lemma ref45 : reference csr45.
Proof.
  apply (checked _ path45).
  - cbv [addr csr45]. lia.
  - exists 846%nat, 835%nat. vm_compute;auto.
  - intros [|[|[|[|[|[|i]]]]]] B;try lia;vm_compute;intuition discriminate.
  - apply (CsrNormalCheck.correct (pages path45)). vm_compute. reflexivity.
  - reflexivity.
Qed.

Definition csr47 := Entry 0x141 bank47
  [(P 72849 826 313); (P 72812 826 442); (P 72761 826 570); (P 72712 431 445); (P 72677 820 507); (P 72627 820 496)] 323818.
Definition path47 := [
  (P 73194 491 95); (P 72882 826 453); (P 72895 826 591); (P 72908 826 711);
  (P 72921 826 821); (P 72938 827 120); (P 72949 827 262); (P 72953 827 401);
  (P 72962 827 539); (P 72975 827 643); (P 72996 827 746); (P 73010 827 849);
  (P 73023 827 952); (P 73036 828 15); (P 73049 828 119); (P 73066 828 223);
  (P 73080 828 326); (P 73101 828 430); (P 73114 828 535); (P 73131 828 645);
  (P 73144 828 754); (P 73157 828 865); (P 73170 829 274); (P 73183 829 850);
  (P 73195 830 325); (P 73200 830 805); (P 73219 831 86); (P 73240 831 362);
  (P 73254 832 142); (P 73267 832 280); (P 73297 836 195); (P 73310 836 692);
  (P 100646 837 281); (P 73280 835 671); (P 224452 160 21)].
Lemma ref47 : reference csr47.
Proof.
  apply (checked _ path47).
  - cbv [addr csr47]. lia.
  - exists 846%nat, 836%nat. vm_compute;auto.
  - intros [|[|[|[|[|[|i]]]]]] B;try lia;vm_compute;intuition discriminate.
  - apply (CsrNormalCheck.correct (pages path47)). vm_compute. reflexivity.
  - reflexivity.
Qed.

Definition csr48 := Entry 0x143 bank48
  [(P 215200 826 228); (P 72787 826 312); (P 72736 826 441); imm; (P 72652 820 347); (P 72602 820 346)] 323818.
Definition path48 := [
  (P 89783 491 120); (P 89457 826 339); (P 89470 826 485); (P 89484 826 615);
  (P 89497 826 735); (P 89514 826 845); (P 89527 827 143); (P 89540 827 285);
  (P 89553 827 424); (P 89566 827 561); (P 89587 827 665); (P 89600 827 768);
  (P 89603 827 871); (P 89608 827 974); (P 89624 828 37); (P 89642 828 141);
  (P 89656 828 245); (P 89680 828 348); (P 89694 828 452); (P 89712 828 557);
  (P 89726 828 667); (P 89741 828 776); (P 89755 828 887); (P 89769 829 296);
  (P 89793 829 872); (P 89807 830 347); (P 89825 830 827); (P 89848 831 108);
  (P 89862 831 384); (P 89865 832 164); (P 89885 839 38); (P 89898 840 37);
  (P 100661 840 204); (P 89868 838 326); (P 224453 160 22)].
Lemma ref48 : reference csr48.
Proof.
  apply (checked _ path48).
  - cbv [addr csr48]. lia.
  - exists 846%nat, 838%nat. vm_compute;auto.
  - intros [|[|[|[|[|[|i]]]]]] B;try lia;vm_compute;intuition discriminate.
  - apply (CsrNormalCheck.correct (pages path48)). vm_compute. reflexivity.
  - reflexivity.
Qed.

Definition lookup (j:nat) :=
  match j with
  | 39%nat => Some csr39
  | 40%nat => Some csr40
  | 41%nat => Some csr41
  | 45%nat => Some csr45
  | 47%nat => Some csr47
  | 48%nat => Some csr48
  | _ => None end.
Lemma references j c : lookup j = Some c -> reference c.
Proof.
  repeat first [discriminate|destruct j].
  all: intro E; inversion E;subst c.
  - exact ref39.
  - exact ref40.
  - exact ref41.
  - exact ref45.
  - exact ref47.
  - exact ref48.
Qed.
End CsrNormalPins.
