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
From Huma Require Import HumaDutBankRef.
Import BankRef.
Module BankPins.
Record info := Entry { addr : Z; cs : field; operands : list pin; result : Z }.
Definition spec_value st c :=
  if enabled st (addr c) then candidate st (operands c) else word st (pre (cs c)).
Definition dut_value old c := word old (result c).
Definition reference c := forall d st, observed d st -> PhysicalGuard.active st ->
  good d st 32 (node (spec (cs c))) (spec_value st c).
Lemma checked c ids :
  0 <= addr c < 2^12 ->
  (exists p n, located p n (pre (cs c)) 32) ->
  (forall i, (i<6)%nat -> operand_ok (atp (operands c) i)) ->
  cone (addr c) (pre (cs c)) ids (operands c) ->
  id (atp ids 31) = spec (cs c) -> reference c.
Proof.
  intros A Q V T N d st H Act. rewrite <- N.
  exact (run _ _ H _ _ _ _ Act A (read_word _ _ H _ _ Q) V T).
Qed.
Definition csr34 := Entry 0x340 bank34
  [(P 215200 826 228); (P 72787 826 312); (P 72736 826 441); imm; (P 72652 820 347); (P 72602 820 346)] 323818.
Definition path34 := [
  (P 81654 491 104); (P 81340 826 321); (P 81353 826 467); (P 81367 826 598);
  (P 81380 826 718); (P 81397 826 828); (P 81410 827 126); (P 81423 827 268);
  (P 81437 827 407); (P 81450 827 544); (P 81471 827 648); (P 81484 827 751);
  (P 81497 827 854); (P 81510 827 957); (P 81523 828 20); (P 81540 828 124);
  (P 81551 828 228); (P 81556 828 331); (P 81571 828 435); (P 81588 828 540);
  (P 81601 828 650); (P 81615 828 759); (P 81628 828 870); (P 81641 829 279);
  (P 81663 829 855); (P 81677 830 330); (P 81694 830 810); (P 81715 831 91);
  (P 81728 831 367); (P 81741 832 147); (P 81754 832 285); (P 100534 832 419)].
Lemma ref34 : reference csr34.
Proof.
  apply (checked _ path34).
  - cbv [addr csr34]. lia.
  - exists 846%nat, 811%nat. vm_compute;auto.
  - intros [|[|[|[|[|[|i]]]]]] B;try lia;unfold operand_ok;intro X;vm_compute in X |- *;try contradiction;auto.
  - vm_compute;repeat split;reflexivity.
  - reflexivity.
Qed.

Definition csr35 := Entry 0x305 bank35
  [(P 80794 826 320); (P 80905 826 448); (P 80880 826 576); (P 80854 431 451); (P 80827 820 513); (P 80819 820 502)] 323818.
Definition path35 := [
  (P 81240 491 103); (P 80922 826 466); (P 80935 826 597); (P 80949 826 717);
  (P 80962 826 827); (P 80983 827 125); (P 80996 827 267); (P 81009 827 406);
  (P 81022 827 543); (P 81035 827 647); (P 81052 827 750); (P 81063 827 853);
  (P 81066 827 956); (P 81075 828 19); (P 81088 828 123); (P 81109 828 227);
  (P 81123 828 330); (P 81140 828 434); (P 81153 828 539); (P 81174 828 649);
  (P 81188 828 758); (P 81201 828 869); (P 81214 829 278); (P 81227 829 854);
  (P 81245 830 329); (P 81258 830 809); (P 81279 831 90); (P 81296 831 366);
  (P 81307 832 146); (P 81310 832 284); (P 81319 832 418); (P 100512 833 32)].
Lemma ref35 : reference csr35.
Proof.
  apply (checked _ path35).
  - cbv [addr csr35]. lia.
  - exists 846%nat, 814%nat. vm_compute;auto.
  - intros [|[|[|[|[|[|i]]]]]] B;try lia;unfold operand_ok;intro X;vm_compute in X |- *;try contradiction;auto.
  - vm_compute;repeat split;reflexivity.
  - reflexivity.
Qed.

Definition csr42 := Entry 0x302 bank42
  [(P 90028 826 341); (P 90100 826 451); (P 90083 826 579); (P 90065 431 454); (P 90040 820 516); (P 90029 820 505)] 323818.
Definition path42 := [
  (P 90341 491 121); (P 90113 826 487); (P 90123 826 617); (P 90132 826 737);
  (P 90141 827 1); (P 90154 827 145); (P 90163 827 287); (P 90172 827 426);
  (P 90181 827 563); (P 90190 827 667); (P 90203 827 770); (P 90212 827 873);
  (P 90221 827 976); (P 90230 828 39); (P 90239 828 143); (P 90252 828 247);
  (P 90261 828 350); (P 90274 828 454); (P 90283 828 559); (P 90296 828 669);
  (P 90305 828 778); (P 90314 828 889); (P 90323 829 298); (P 90332 829 874);
  (P 90346 830 349); (P 90356 830 829); (P 90381 831 110); (P 90412 831 386);
  (P 90433 832 166); (P 90454 832 300); (P 90475 832 434); (P 100485 833 48)].
Lemma ref42 : reference csr42.
Proof.
  apply (checked _ path42).
  - cbv [addr csr42]. lia.
  - exists 846%nat, 803%nat. vm_compute;auto.
  - intros [|[|[|[|[|[|i]]]]]] B;try lia;unfold operand_ok;intro X;vm_compute in X |- *;try contradiction;auto.
  - vm_compute;repeat split;reflexivity.
  - reflexivity.
Qed.

Definition csr43 := Entry 0x303 bank43
  [(P 90494 826 342); (P 90542 826 452); (P 90537 826 580); (P 90530 431 455); (P 90519 820 517); (P 90509 820 506)] 57389.
Definition path43 := [
  (P 90703 491 122); (P 90550 826 488); (P 90555 826 618); (P 90560 826 738);
  (P 90565 827 2); (P 90569 827 146); (P 90570 827 288); (P 90578 827 427);
  (P 90583 827 564); (P 90588 827 668); (P 90595 827 771); (P 90600 827 874);
  (P 90602 827 977); (P 90605 828 40); (P 90606 828 144); (P 90612 828 248);
  (P 90621 828 351); (P 90634 828 455); (P 90644 828 560); (P 90657 828 670);
  (P 90666 828 779); (P 90675 828 890); (P 90684 829 299); (P 90694 829 875);
  (P 90708 830 350); (P 90717 830 830); (P 90731 831 111); (P 90744 831 387);
  (P 90753 832 167); (P 90762 832 301); (P 90771 832 435); (P 100494 833 49)].
Lemma ref43 : reference csr43.
Proof.
  apply (checked _ path43).
  - cbv [addr csr43]. lia.
  - exists 846%nat, 806%nat. vm_compute;auto.
  - intros [|[|[|[|[|[|i]]]]]] B;try lia;unfold operand_ok;intro X;vm_compute in X |- *;try contradiction;auto.
  - vm_compute;repeat split;reflexivity.
  - reflexivity.
Qed.

Definition csr46 := Entry 0x105 bank46
  [(P 215200 826 228); (P 72787 826 312); (P 72736 826 441); imm; (P 72652 820 347); (P 72602 820 346)] 323818.
Definition path46 := [
  (P 88060 491 116); (P 87743 826 335); (P 87756 826 481); (P 87769 826 611);
  (P 87782 826 731); (P 87803 826 841); (P 87816 827 139); (P 87829 827 281);
  (P 87842 827 420); (P 87855 827 557); (P 87872 827 661); (P 87885 827 764);
  (P 87896 827 867); (P 87900 827 970); (P 87909 828 33); (P 87930 828 137);
  (P 87943 828 241); (P 87961 828 344); (P 87974 828 448); (P 87995 828 553);
  (P 88008 828 663); (P 88021 828 772); (P 88034 828 883); (P 88047 829 292);
  (P 88065 829 868); (P 88078 830 343); (P 88099 830 823); (P 88116 831 104);
  (P 88129 831 380); (P 88140 832 160); (P 88144 832 296); (P 100618 832 430)].
Lemma ref46 : reference csr46.
Proof.
  apply (checked _ path46).
  - cbv [addr csr46]. lia.
  - exists 846%nat, 839%nat. vm_compute;auto.
  - intros [|[|[|[|[|[|i]]]]]] B;try lia;unfold operand_ok;intro X;vm_compute in X |- *;try contradiction;auto.
  - vm_compute;repeat split;reflexivity.
  - reflexivity.
Qed.

Definition csr52 := Entry 0x140 bank52
  [(P 215200 826 228); (P 72787 826 312); (P 72736 826 441); imm; (P 72652 820 347); (P 72602 820 346)] 323818.
Definition path52 := [
  (P 88891 491 118); (P 88591 826 337); (P 88604 826 483); (P 88617 826 613);
  (P 88628 826 733); (P 88633 826 843); (P 88648 827 141); (P 88661 827 283);
  (P 88674 827 422); (P 88687 827 559); (P 88704 827 663); (P 88717 827 766);
  (P 88730 827 869); (P 88743 827 972); (P 88756 828 35); (P 88777 828 139);
  (P 88790 828 243); (P 88807 828 346); (P 88820 828 450); (P 88841 828 555);
  (P 88854 828 665); (P 88867 828 774); (P 88871 828 885); (P 88876 829 294);
  (P 88896 829 870); (P 88909 830 345); (P 88931 830 825); (P 88948 831 106);
  (P 88961 831 382); (P 88974 832 162); (P 88987 832 298); (P 100633 832 432)].
Lemma ref52 : reference csr52.
Proof.
  apply (checked _ path52).
  - cbv [addr csr52]. lia.
  - exists 846%nat, 837%nat. vm_compute;auto.
  - intros [|[|[|[|[|[|i]]]]]] B;try lia;unfold operand_ok;intro X;vm_compute in X |- *;try contradiction;auto.
  - vm_compute;repeat split;reflexivity.
  - reflexivity.
Qed.

Definition csr53 := Entry 0x180 bank53
  [(P 215200 826 228); (P 72787 826 312); (P 72736 826 441); imm; (P 72652 820 347); (P 72602 820 346)] 323818.
Definition path53 := [
  (P 216555 491 125); (P 89901 826 340); (P 89913 826 486); (P 89926 826 616);
  (P 89937 826 736); (P 89945 827 0); (P 89954 827 144); (P 89963 827 286);
  (P 89979 827 425); (P 89990 827 562); (P 89991 827 666); (P 89992 827 769);
  (P 89993 827 872); (P 89994 827 975); (P 89995 828 38); (P 89996 828 142);
  (P 89997 828 246); (P 89998 828 349); (P 89999 828 453); (P 90000 828 558);
  (P 90001 828 668); (P 90003 828 777); (P 90004 828 888); (P 90005 829 297);
  (P 90006 829 873); (P 90007 830 348); (P 90009 830 828); (P 90010 831 109);
  (P 90011 831 385); (P 90012 832 165); (P 90013 832 299); (P 100662 832 433)].
Lemma ref53 : reference csr53.
Proof.
  apply (checked _ path53).
  - cbv [addr csr53]. lia.
  - exists 846%nat, 834%nat. vm_compute;auto.
  - intros [|[|[|[|[|[|i]]]]]] B;try lia;unfold operand_ok;intro X;vm_compute in X |- *;try contradiction;auto.
  - vm_compute;repeat split;reflexivity.
  - reflexivity.
Qed.

Definition lookup (j:nat) :=
  match j with
  | 34%nat => Some csr34
  | 35%nat => Some csr35
  | 42%nat => Some csr42
  | 43%nat => Some csr43
  | 46%nat => Some csr46
  | 52%nat => Some csr52
  | 53%nat => Some csr53
  | _ => None end.
Lemma references j c : lookup j = Some c -> reference c.
Proof.
  repeat first [discriminate|destruct j].
  all: intro E; inversion E;subst c.
  - exact ref34.
  - exact ref35.
  - exact ref42.
  - exact ref43.
  - exact ref46.
  - exact ref52.
  - exact ref53.
Qed.
End BankPins.
