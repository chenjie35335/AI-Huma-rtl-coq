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
Module Decode15.
Import Bus ReadZero ReadTree LoadLogic Select.
Definition field := Tap 209152 32 (Some 15) 197 62.
Definition selectors := [
  (L 209387 198%nat 110%nat,L 210236 417%nat 191%nat);
  (L 209402 198%nat 111%nat,L 210234 415%nat 857%nat);
  (L 209404 198%nat 112%nat,L 210219 413%nat 4%nat);
  (L 209413 198%nat 113%nat,L 210212 406%nat 655%nat);
  (L 209426 198%nat 114%nat,L 210210 403%nat 365%nat);
  (L 209427 198%nat 115%nat,L 210196 399%nat 226%nat);
  (L 209438 198%nat 116%nat,L 210189 393%nat 130%nat);
  (L 209449 198%nat 117%nat,L 210186 391%nat 712%nat);
  (L 209462 198%nat 118%nat,L 210172 389%nat 117%nat);
  (L 209471 198%nat 119%nat,L 210165 387%nat 234%nat);
  (L 209472 198%nat 120%nat,L 210163 384%nat 1209%nat);
  (L 209487 198%nat 121%nat,L 210149 383%nat 795%nat);
  (L 209496 198%nat 122%nat,L 210142 381%nat 627%nat);
  (L 209511 198%nat 123%nat,L 210140 380%nat 252%nat);
  (L 209517 198%nat 124%nat,L 210126 378%nat 67%nat);
  (L 209522 198%nat 125%nat,L 210119 365%nat 167%nat);
  (L 209537 198%nat 126%nat,L 210117 360%nat 566%nat);
  (L 209540 198%nat 127%nat,L 210103 360%nat 134%nat);
  (L 209545 198%nat 128%nat,L 210096 359%nat 135%nat);
  (L 209562 198%nat 129%nat,L 210094 358%nat 373%nat);
  (L 209564 198%nat 130%nat,L 210080 357%nat 383%nat);
  (L 209569 198%nat 131%nat,L 210073 356%nat 371%nat);
  (L 209585 198%nat 132%nat,L 210070 355%nat 550%nat);
  (L 209587 198%nat 133%nat,L 210055 352%nat 411%nat);
  (L 209593 198%nat 134%nat,L 210049 348%nat 593%nat);
  (L 209608 198%nat 135%nat,L 210047 346%nat 533%nat);
  (L 209610 198%nat 136%nat,L 210031 343%nat 489%nat);
  (L 209617 198%nat 137%nat,L 210025 339%nat 653%nat);
  (L 209631 198%nat 138%nat,L 210023 335%nat 171%nat);
  (L 209633 198%nat 139%nat,L 210007 330%nat 101%nat);
  (L 209642 198%nat 140%nat,L 210002 325%nat 537%nat);
  (L 209655 198%nat 141%nat,L 209999 323%nat 272%nat);
  (L 209656 198%nat 142%nat,L 209983 318%nat 426%nat);
  (L 209667 198%nat 143%nat,L 209978 309%nat 321%nat);
  (L 209679 198%nat 144%nat,L 209973 306%nat 551%nat);
  (L 209680 198%nat 145%nat,L 209958 302%nat 880%nat);
  (L 209693 198%nat 146%nat,L 209955 298%nat 1104%nat);
  (L 209702 198%nat 147%nat,L 209948 296%nat 572%nat);
  (L 209703 198%nat 148%nat,L 209933 295%nat 253%nat);
  (L 209719 198%nat 149%nat,L 209932 288%nat 247%nat);
  (L 209726 198%nat 150%nat,L 209923 287%nat 147%nat);
  (L 209729 198%nat 151%nat,L 209910 286%nat 87%nat);
  (L 209169 198%nat 102%nat,L 209909 279%nat 560%nat);
  (L 209176 198%nat 103%nat,L 209898 278%nat 703%nat);
  (L 209190 198%nat 104%nat,L 209887 277%nat 141%nat);
  (L 209193 198%nat 105%nat,L 209886 270%nat 476%nat);
  (L 209204 198%nat 106%nat,L 209873 269%nat 642%nat);
  (L 209215 198%nat 107%nat,L 209864 268%nat 525%nat);
  (L 209216 198%nat 108%nat,L 209862 268%nat 151%nat);
  (L 209231 198%nat 109%nat,L 209848 267%nat 728%nat);
  (L 209744 198%nat 152%nat,L 209841 266%nat 186%nat);
  (L 209749 198%nat 153%nat,L 209839 251%nat 351%nat);
  (L 209754 198%nat 154%nat,L 209824 250%nat 404%nat);
  (L 209769 198%nat 155%nat,L 209818 247%nat 376%nat);
  (L 209772 198%nat 156%nat,L 209816 246%nat 111%nat);
  (L 209777 198%nat 157%nat,L 209800 221%nat 677%nat);
  (L 209793 198%nat 158%nat,L 209795 217%nat 157%nat)].
Definition addresses := [
  (L 209496 198%nat 122%nat,L 65724 526%nat 946%nat);
  (L 209511 198%nat 123%nat,L 64009 525%nat 149%nat);
  (L 209517 198%nat 124%nat,L 62368 524%nat 231%nat);
  (L 209522 198%nat 125%nat,L 60736 522%nat 1075%nat);
  (L 209537 198%nat 126%nat,L 59056 521%nat 123%nat);
  (L 209540 198%nat 127%nat,L 57426 518%nat 1010%nat);
  (L 209545 198%nat 128%nat,L 56459 517%nat 143%nat);
  (L 209562 198%nat 129%nat,L 54559 513%nat 116%nat);
  (L 209587 198%nat 133%nat,L 53386 511%nat 33%nat);
  (L 209593 198%nat 134%nat,L 52166 508%nat 673%nat);
  (L 209608 198%nat 135%nat,L 50679 506%nat 49%nat);
  (L 209610 198%nat 136%nat,L 48221 504%nat 715%nat);
  (L 209617 198%nat 137%nat,L 45474 504%nat 348%nat);
  (L 209631 198%nat 138%nat,L 43425 503%nat 601%nat);
  (L 209633 198%nat 139%nat,L 40929 502%nat 639%nat);
  (L 209642 198%nat 140%nat,L 38431 501%nat 862%nat);
  (L 209655 198%nat 141%nat,L 35921 501%nat 313%nat);
  (L 209656 198%nat 142%nat,L 34645 500%nat 211%nat);
  (L 209667 198%nat 143%nat,L 33063 491%nat 94%nat);
  (L 209679 198%nat 144%nat,L 31569 486%nat 293%nat);
  (L 209680 198%nat 145%nat,L 30057 484%nat 136%nat);
  (L 209693 198%nat 146%nat,L 28509 483%nat 59%nat);
  (L 209702 198%nat 147%nat,L 26942 481%nat 916%nat);
  (L 209703 198%nat 148%nat,L 25567 478%nat 195%nat);
  (L 209719 198%nat 149%nat,L 24012 475%nat 281%nat);
  (L 209726 198%nat 150%nat,L 22199 473%nat 312%nat);
  (L 209729 198%nat 151%nat,L 20895 471%nat 53%nat);
  (L 209169 198%nat 102%nat,L 19513 468%nat 1%nat);
  (L 209176 198%nat 103%nat,L 19464 465%nat 216%nat);
  (L 209190 198%nat 104%nat,L 19406 463%nat 220%nat);
  (L 209193 198%nat 105%nat,L 18890 458%nat 368%nat);
  (L 209204 198%nat 106%nat,L 16158 456%nat 866%nat);
  (L 209215 198%nat 107%nat,L 15129 455%nat 264%nat);
  (L 209216 198%nat 108%nat,L 13711 453%nat 1%nat);
  (L 209231 198%nat 109%nat,L 9980 451%nat 921%nat);
  (L 209744 198%nat 152%nat,L 7172 451%nat 194%nat);
  (L 209749 198%nat 153%nat,L 6984 447%nat 404%nat);
  (L 209754 198%nat 154%nat,L 6758 444%nat 2%nat);
  (L 209769 198%nat 155%nat,L 6530 440%nat 576%nat);
  (L 209772 198%nat 156%nat,L 6303 436%nat 937%nat);
  (L 209777 198%nat 157%nat,L 6074 433%nat 640%nat);
  (L 209793 198%nat 158%nat,L 5164 431%nat 443%nat)].
Definition enables := [
  (L 209496 198%nat 122%nat,L 65711 360%nat 565%nat);
  (L 209511 198%nat 123%nat,L 65701 360%nat 133%nat);
  (L 209517 198%nat 124%nat,L 65696 359%nat 134%nat);
  (L 209522 198%nat 125%nat,L 65687 358%nat 372%nat);
  (L 209537 198%nat 126%nat,L 65682 357%nat 382%nat);
  (L 209540 198%nat 127%nat,L 65673 356%nat 370%nat);
  (L 209545 198%nat 128%nat,L 65668 355%nat 549%nat);
  (L 209562 198%nat 129%nat,L 65659 352%nat 410%nat);
  (L 209587 198%nat 133%nat,L 65654 348%nat 592%nat);
  (L 209593 198%nat 134%nat,L 65645 346%nat 532%nat);
  (L 209608 198%nat 135%nat,L 65640 343%nat 488%nat);
  (L 209610 198%nat 136%nat,L 48209 339%nat 652%nat);
  (L 209617 198%nat 137%nat,L 48203 335%nat 170%nat);
  (L 209631 198%nat 138%nat,L 48197 330%nat 100%nat);
  (L 209633 198%nat 139%nat,L 48186 325%nat 536%nat);
  (L 209642 198%nat 140%nat,L 48174 323%nat 271%nat);
  (L 209655 198%nat 141%nat,L 48163 318%nat 425%nat);
  (L 209656 198%nat 142%nat,L 48152 309%nat 320%nat);
  (L 209667 198%nat 143%nat,L 48142 306%nat 550%nat);
  (L 209679 198%nat 144%nat,L 48136 302%nat 879%nat);
  (L 209680 198%nat 145%nat,L 48125 298%nat 1103%nat);
  (L 209693 198%nat 146%nat,L 48114 296%nat 571%nat);
  (L 209702 198%nat 147%nat,L 48103 295%nat 252%nat);
  (L 209703 198%nat 148%nat,L 48095 288%nat 246%nat);
  (L 209719 198%nat 149%nat,L 48084 287%nat 146%nat);
  (L 209726 198%nat 150%nat,L 48072 286%nat 86%nat);
  (L 209729 198%nat 151%nat,L 48061 279%nat 559%nat);
  (L 209169 198%nat 102%nat,L 48050 278%nat 702%nat);
  (L 209176 198%nat 103%nat,L 48039 277%nat 140%nat);
  (L 209190 198%nat 104%nat,L 48028 270%nat 475%nat);
  (L 209193 198%nat 105%nat,L 48017 269%nat 641%nat);
  (L 209204 198%nat 106%nat,L 48006 268%nat 524%nat);
  (L 209215 198%nat 107%nat,L 48001 268%nat 150%nat);
  (L 209216 198%nat 108%nat,L 47998 267%nat 727%nat);
  (L 209231 198%nat 109%nat,L 47992 266%nat 185%nat);
  (L 209744 198%nat 152%nat,L 47981 251%nat 350%nat);
  (L 209749 198%nat 153%nat,L 47970 250%nat 403%nat);
  (L 209754 198%nat 154%nat,L 47959 247%nat 375%nat);
  (L 209769 198%nat 155%nat,L 47948 246%nat 110%nat);
  (L 209772 198%nat 156%nat,L 47937 221%nat 676%nat);
  (L 209777 198%nat 157%nat,L 47932 217%nat 156%nat);
  (L 209793 198%nat 158%nat,L 209793 198%nat 158%nat)].
Lemma projection_rows : ReadTree.chain (tap_expr 5 field) selectors.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma address_rows : ReadTree.chain (node 210259) addresses.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma enable_rows : disjunction enables.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma complete st : any st (tests enables) = true -> any st (tests selectors) = true.
Proof. apply any_in. apply subset. vm_compute; reflexivity. Qed.
Lemma flags st : any st (tests enables) = any st (tests addresses).
Proof. reflexivity. Qed.
End Decode15.
