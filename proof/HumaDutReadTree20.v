From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutReadTree.
Module Decode20.
Import Bus ReadZero ReadTree LoadLogic Select.
Definition field := Tap 209152 32 (Some 20) 197 62.
Definition selectors := [
  (L 209449 198%nat 117%nat,L 214468 330%nat 99%nat);
  (L 209496 198%nat 122%nat,L 214458 325%nat 535%nat);
  (L 209511 198%nat 123%nat,L 214443 323%nat 270%nat);
  (L 209517 198%nat 124%nat,L 214433 318%nat 424%nat);
  (L 209522 198%nat 125%nat,L 214423 309%nat 319%nat);
  (L 209537 198%nat 126%nat,L 214407 306%nat 549%nat);
  (L 209540 198%nat 127%nat,L 214399 302%nat 878%nat);
  (L 209545 198%nat 128%nat,L 214388 298%nat 1102%nat);
  (L 209562 198%nat 129%nat,L 214378 296%nat 570%nat);
  (L 209587 198%nat 133%nat,L 214363 295%nat 251%nat);
  (L 209593 198%nat 134%nat,L 214352 288%nat 245%nat);
  (L 209608 198%nat 135%nat,L 214342 287%nat 145%nat);
  (L 209610 198%nat 136%nat,L 214327 286%nat 85%nat);
  (L 209617 198%nat 137%nat,L 214319 279%nat 558%nat);
  (L 209631 198%nat 138%nat,L 214308 278%nat 701%nat);
  (L 209633 198%nat 139%nat,L 214298 277%nat 139%nat);
  (L 209642 198%nat 140%nat,L 214283 270%nat 474%nat);
  (L 209655 198%nat 141%nat,L 214273 269%nat 640%nat);
  (L 209656 198%nat 142%nat,L 214263 268%nat 523%nat);
  (L 209169 198%nat 102%nat,L 214248 268%nat 149%nat);
  (L 209176 198%nat 103%nat,L 214240 267%nat 726%nat);
  (L 209190 198%nat 104%nat,L 214229 266%nat 184%nat);
  (L 209744 198%nat 152%nat,L 214219 251%nat 349%nat);
  (L 209749 198%nat 153%nat,L 214204 250%nat 402%nat);
  (L 209754 198%nat 154%nat,L 214194 247%nat 374%nat);
  (L 209769 198%nat 155%nat,L 214183 246%nat 109%nat);
  (L 209772 198%nat 156%nat,L 214168 221%nat 675%nat);
  (L 209777 198%nat 157%nat,L 214160 217%nat 155%nat)].
Definition addresses := [
  (L 209496 198%nat 122%nat,L 65908 419%nat 81%nat);
  (L 209511 198%nat 123%nat,L 64022 417%nat 190%nat);
  (L 209517 198%nat 124%nat,L 62381 415%nat 856%nat);
  (L 209522 198%nat 125%nat,L 60749 413%nat 3%nat);
  (L 209537 198%nat 126%nat,L 59069 406%nat 654%nat);
  (L 209540 198%nat 127%nat,L 57434 403%nat 364%nat);
  (L 209545 198%nat 128%nat,L 56473 399%nat 225%nat);
  (L 209562 198%nat 129%nat,L 54564 393%nat 129%nat);
  (L 209587 198%nat 133%nat,L 53393 391%nat 711%nat);
  (L 209593 198%nat 134%nat,L 52170 389%nat 116%nat);
  (L 209608 198%nat 135%nat,L 50700 387%nat 233%nat);
  (L 209610 198%nat 136%nat,L 48242 384%nat 1208%nat);
  (L 209617 198%nat 137%nat,L 45488 383%nat 794%nat);
  (L 209631 198%nat 138%nat,L 43443 381%nat 626%nat);
  (L 209633 198%nat 139%nat,L 40950 380%nat 251%nat);
  (L 209642 198%nat 140%nat,L 38452 378%nat 65%nat);
  (L 209655 198%nat 141%nat,L 35936 365%nat 165%nat);
  (L 209656 198%nat 142%nat,L 34666 360%nat 564%nat);
  (L 209169 198%nat 102%nat,L 19531 360%nat 132%nat);
  (L 209176 198%nat 103%nat,L 19475 359%nat 133%nat);
  (L 209190 198%nat 104%nat,L 19419 358%nat 370%nat);
  (L 209744 198%nat 152%nat,L 7186 357%nat 380%nat);
  (L 209749 198%nat 153%nat,L 7005 356%nat 368%nat);
  (L 209754 198%nat 154%nat,L 6778 355%nat 547%nat);
  (L 209769 198%nat 155%nat,L 6550 352%nat 408%nat);
  (L 209772 198%nat 156%nat,L 6324 348%nat 590%nat);
  (L 209777 198%nat 157%nat,L 6095 346%nat 499%nat)].
Definition enables := [
  (L 209496 198%nat 122%nat,L 65894 323%nat 269%nat);
  (L 209511 198%nat 123%nat,L 65889 318%nat 423%nat);
  (L 209517 198%nat 124%nat,L 65880 309%nat 318%nat);
  (L 209522 198%nat 125%nat,L 65875 306%nat 548%nat);
  (L 209537 198%nat 126%nat,L 65866 302%nat 877%nat);
  (L 209540 198%nat 127%nat,L 65861 298%nat 1101%nat);
  (L 209545 198%nat 128%nat,L 65852 296%nat 569%nat);
  (L 209562 198%nat 129%nat,L 65845 295%nat 250%nat);
  (L 209587 198%nat 133%nat,L 65842 288%nat 244%nat);
  (L 209593 198%nat 134%nat,L 65839 287%nat 144%nat);
  (L 209608 198%nat 135%nat,L 65838 286%nat 84%nat);
  (L 209610 198%nat 136%nat,L 65835 279%nat 557%nat);
  (L 209617 198%nat 137%nat,L 65826 278%nat 700%nat);
  (L 209631 198%nat 138%nat,L 65821 277%nat 138%nat);
  (L 209633 198%nat 139%nat,L 65812 270%nat 473%nat);
  (L 209642 198%nat 140%nat,L 65807 269%nat 639%nat);
  (L 209655 198%nat 141%nat,L 65798 268%nat 521%nat);
  (L 209656 198%nat 142%nat,L 65793 268%nat 145%nat);
  (L 209169 198%nat 102%nat,L 65784 267%nat 722%nat);
  (L 209176 198%nat 103%nat,L 65779 266%nat 180%nat);
  (L 209190 198%nat 104%nat,L 65770 251%nat 345%nat);
  (L 209744 198%nat 152%nat,L 65765 250%nat 398%nat);
  (L 209749 198%nat 153%nat,L 65756 247%nat 370%nat);
  (L 209754 198%nat 154%nat,L 65751 246%nat 105%nat);
  (L 209769 198%nat 155%nat,L 65742 221%nat 671%nat);
  (L 209772 198%nat 156%nat,L 65737 217%nat 151%nat);
  (L 209777 198%nat 157%nat,L 209777 198%nat 157%nat)].
Lemma projection_rows : ReadTree.chain (tap_expr 5 field) selectors.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma address_rows : ReadTree.chain (node 214502) addresses.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma enable_rows : disjunction enables.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma complete st : any st (tests enables) = true -> any st (tests selectors) = true.
Proof. apply any_in. apply subset. vm_compute; reflexivity. Qed.
Lemma flags st : any st (tests enables) = any st (tests addresses).
Proof. reflexivity. Qed.
End Decode20.
