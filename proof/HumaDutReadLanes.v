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
From Huma Require Import HumaDutReadBank HumaDutReadPort.
Module ReadLanes.
Import Bus ReadBank ReadPort.
Record lane := Pair { inst:Z; ip:nat; inx:nat; rows:bank; lhs:port; rhs:port }.
Definition wired l := ready (rows l) /\
  proper 5 (Tap (inst l) 32 (Some 15) (ip l) (inx l)) /\
  proper 5 (Tap (inst l) 32 (Some 20) (ip l) (inx l)) /\
  cert (rows l) (inst l) 15 (lhs l) /\ cert (rows l) (inst l) 20 (rhs l).
Ltac check_lane :=
  unfold wired,ready,block;
  repeat match goal with
  | |- _ /\ _ => split
  | |- Forall _ _ => apply taps_all
  end; vm_compute; repeat constructor; discriminate.

(* Per-slot 32 entries, two address networks and two data networks.
   These are certificates checked against the elaborated circuit. *)
Definition slot0 := Pair 232168 846%nat 202%nat
    (Bank [Tap 234164 32 None 847%nat 842%nat; Tap 234175 32 None 847%nat 853%nat; Tap 234186 32 None 847%nat 864%nat; Tap 234189 32 None 847%nat 867%nat; Tap 234190 32 None 847%nat 868%nat; Tap 234191 32 None 847%nat 869%nat; Tap 234192 32 None 847%nat 870%nat; Tap 234193 32 None 847%nat 871%nat]
          [Tap 234194 32 None 847%nat 872%nat; Tap 234195 32 None 847%nat 873%nat; Tap 234165 32 None 847%nat 843%nat; Tap 234166 32 None 847%nat 844%nat; Tap 234167 32 None 847%nat 845%nat; Tap 234168 32 None 847%nat 846%nat; Tap 234169 32 None 847%nat 847%nat; Tap 234170 32 None 847%nat 848%nat]
          [Tap 234171 32 None 847%nat 849%nat; Tap 234172 32 None 847%nat 850%nat; Tap 234173 32 None 847%nat 851%nat; Tap 234174 32 None 847%nat 852%nat; Tap 234176 32 None 847%nat 854%nat; Tap 234177 32 None 847%nat 855%nat; Tap 234178 32 None 847%nat 856%nat; Tap 234179 32 None 847%nat 857%nat]
          [Tap 234180 32 None 847%nat 858%nat; Tap 234181 32 None 847%nat 859%nat; Tap 234182 32 None 847%nat 860%nat; Tap 234183 32 None 847%nat 861%nat; Tap 234184 32 None 847%nat 862%nat; Tap 234185 32 None 847%nat 863%nat; Tap 234187 32 None 847%nat 865%nat; Tap 234188 32 None 847%nat 866%nat])
    (Port 200598 200606 200613 200621 200629 364908 364909 13%nat 130%nat 56%nat 202%nat 56%nat 203%nat 95%nat 553%nat 105%nat 86%nat 1%nat 360%nat 1%nat 361%nat)
    (Port 200643 200651 200658 200667 200675 364910 364911 13%nat 131%nat 56%nat 204%nat 56%nat 205%nat 95%nat 554%nat 105%nat 87%nat 1%nat 362%nat 1%nat 363%nat).
Lemma checked0 : wired slot0.
Proof. check_lane. Qed.
Definition slot1 := Pair 232203 846%nat 237%nat
    (Bank [Tap 358730 32 None 116%nat 396%nat; Tap 358282 32 None 116%nat 395%nat; Tap 357851 32 None 116%nat 394%nat; Tap 357432 32 None 116%nat 393%nat; Tap 357010 32 None 116%nat 392%nat; Tap 356583 32 None 116%nat 391%nat; Tap 356131 32 None 116%nat 390%nat; Tap 355681 32 None 116%nat 389%nat]
          [Tap 355229 32 None 116%nat 388%nat; Tap 354778 32 None 116%nat 387%nat; Tap 354340 32 None 116%nat 386%nat; Tap 353921 32 None 116%nat 385%nat; Tap 353477 32 None 116%nat 384%nat; Tap 353071 32 None 116%nat 383%nat; Tap 352645 32 None 116%nat 382%nat; Tap 352219 32 None 116%nat 381%nat]
          [Tap 351769 32 None 116%nat 380%nat; Tap 351321 32 None 116%nat 379%nat; Tap 350863 32 None 116%nat 378%nat; Tap 350411 32 None 116%nat 377%nat; Tap 349967 32 None 116%nat 376%nat; Tap 349525 32 None 116%nat 375%nat; Tap 349082 32 None 116%nat 374%nat; Tap 348681 32 None 116%nat 373%nat]
          [Tap 348274 32 None 116%nat 372%nat; Tap 347856 32 None 116%nat 371%nat; Tap 347406 32 None 116%nat 370%nat; Tap 346954 32 None 116%nat 369%nat; Tap 346510 32 None 116%nat 368%nat; Tap 346051 32 None 116%nat 367%nat; Tap 345598 32 None 116%nat 366%nat; Tap 345156 32 None 116%nat 365%nat])
    (Port 201446 201454 201462 201469 201477 364920 364921 13%nat 132%nat 56%nat 206%nat 120%nat 120%nat 122%nat 683%nat 125%nat 229%nat 1%nat 364%nat 1%nat 365%nat)
    (Port 201491 201500 201508 201514 201522 364922 364923 13%nat 133%nat 56%nat 207%nat 120%nat 121%nat 122%nat 684%nat 125%nat 230%nat 1%nat 366%nat 1%nat 367%nat).
Lemma checked1 : wired slot1.
Proof. check_lane. Qed.
Definition slot2 := Pair 232238 846%nat 272%nat
    (Bank [Tap 358729 32 None 120%nat 122%nat; Tap 358281 32 None 120%nat 119%nat; Tap 357850 32 None 120%nat 118%nat; Tap 357431 32 None 120%nat 117%nat; Tap 357009 32 None 120%nat 116%nat; Tap 356582 32 None 120%nat 115%nat; Tap 356130 32 None 120%nat 114%nat; Tap 355680 32 None 120%nat 113%nat]
          [Tap 355227 32 None 120%nat 112%nat; Tap 354777 32 None 120%nat 111%nat; Tap 354339 32 None 120%nat 110%nat; Tap 353920 32 None 120%nat 109%nat; Tap 353476 32 None 120%nat 108%nat; Tap 353070 32 None 120%nat 107%nat; Tap 352644 32 None 120%nat 106%nat; Tap 352218 32 None 120%nat 105%nat]
          [Tap 351768 32 None 120%nat 104%nat; Tap 351320 32 None 120%nat 103%nat; Tap 350862 32 None 120%nat 102%nat; Tap 350410 32 None 120%nat 101%nat; Tap 349966 32 None 120%nat 100%nat; Tap 349523 32 None 120%nat 99%nat; Tap 349081 32 None 120%nat 98%nat; Tap 348680 32 None 120%nat 97%nat]
          [Tap 348273 32 None 120%nat 96%nat; Tap 347855 32 None 120%nat 95%nat; Tap 347405 32 None 120%nat 94%nat; Tap 346953 32 None 120%nat 93%nat; Tap 346509 32 None 120%nat 92%nat; Tap 346050 32 None 120%nat 91%nat; Tap 345597 32 None 120%nat 90%nat; Tap 345155 32 None 120%nat 89%nat])
    (Port 202295 202302 202310 202318 202325 364932 364933 13%nat 134%nat 56%nat 208%nat 122%nat 685%nat 125%nat 231%nat 130%nat 52%nat 1%nat 368%nat 1%nat 369%nat)
    (Port 202341 202347 202355 202363 202370 364934 364935 13%nat 135%nat 56%nat 209%nat 122%nat 686%nat 125%nat 232%nat 130%nat 53%nat 1%nat 370%nat 1%nat 371%nat).
Lemma checked2 : wired slot2.
Proof. check_lane. Qed.
Definition slot3 := Pair 232273 846%nat 307%nat
    (Bank [Tap 358728 32 None 122%nat 687%nat; Tap 358280 32 None 122%nat 682%nat; Tap 357849 32 None 122%nat 681%nat; Tap 357430 32 None 122%nat 680%nat; Tap 357007 32 None 122%nat 679%nat; Tap 356581 32 None 122%nat 678%nat; Tap 356129 32 None 122%nat 677%nat; Tap 355679 32 None 122%nat 676%nat]
          [Tap 355226 32 None 122%nat 675%nat; Tap 354776 32 None 122%nat 674%nat; Tap 354338 32 None 122%nat 673%nat; Tap 353919 32 None 122%nat 672%nat; Tap 353475 32 None 122%nat 671%nat; Tap 353069 32 None 122%nat 670%nat; Tap 352643 32 None 122%nat 669%nat; Tap 352217 32 None 122%nat 668%nat]
          [Tap 351767 32 None 122%nat 667%nat; Tap 351319 32 None 122%nat 666%nat; Tap 350861 32 None 122%nat 665%nat; Tap 350409 32 None 122%nat 664%nat; Tap 349965 32 None 122%nat 663%nat; Tap 349522 32 None 122%nat 662%nat; Tap 349080 32 None 122%nat 661%nat; Tap 348679 32 None 122%nat 660%nat]
          [Tap 348272 32 None 122%nat 659%nat; Tap 347854 32 None 122%nat 658%nat; Tap 347404 32 None 122%nat 657%nat; Tap 346952 32 None 122%nat 656%nat; Tap 346508 32 None 122%nat 655%nat; Tap 346049 32 None 122%nat 654%nat; Tap 345596 32 None 122%nat 653%nat; Tap 345154 32 None 122%nat 652%nat])
    (Port 203074 203075 203076 203077 203078 364944 364945 13%nat 136%nat 56%nat 210%nat 125%nat 233%nat 130%nat 54%nat 132%nat 141%nat 1%nat 372%nat 1%nat 373%nat)
    (Port 203079 203080 203081 203082 203083 364946 364947 13%nat 137%nat 56%nat 211%nat 125%nat 234%nat 130%nat 55%nat 132%nat 142%nat 1%nat 374%nat 1%nat 375%nat).
Lemma checked3 : wired slot3.
Proof. check_lane. Qed.
Definition slot4 := Pair 232308 846%nat 342%nat
    (Bank [Tap 358727 32 None 125%nat 235%nat; Tap 358279 32 None 125%nat 228%nat; Tap 357848 32 None 125%nat 227%nat; Tap 357428 32 None 125%nat 226%nat; Tap 357006 32 None 125%nat 225%nat; Tap 356579 32 None 125%nat 224%nat; Tap 356128 32 None 125%nat 223%nat; Tap 355678 32 None 125%nat 222%nat]
          [Tap 355225 32 None 125%nat 221%nat; Tap 354775 32 None 125%nat 220%nat; Tap 354337 32 None 125%nat 219%nat; Tap 353918 32 None 125%nat 218%nat; Tap 353474 32 None 125%nat 217%nat; Tap 353068 32 None 125%nat 216%nat; Tap 352642 32 None 125%nat 215%nat; Tap 352216 32 None 125%nat 214%nat]
          [Tap 351766 32 None 125%nat 213%nat; Tap 351318 32 None 125%nat 212%nat; Tap 350860 32 None 125%nat 211%nat; Tap 350408 32 None 125%nat 210%nat; Tap 349964 32 None 125%nat 209%nat; Tap 349521 32 None 125%nat 208%nat; Tap 349079 32 None 125%nat 207%nat; Tap 348678 32 None 125%nat 206%nat]
          [Tap 348271 32 None 125%nat 205%nat; Tap 347853 32 None 125%nat 204%nat; Tap 347402 32 None 125%nat 203%nat; Tap 346951 32 None 125%nat 202%nat; Tap 346507 32 None 125%nat 201%nat; Tap 346048 32 None 125%nat 200%nat; Tap 345594 32 None 125%nat 199%nat; Tap 345153 32 None 125%nat 198%nat])
    (Port 203813 203824 203835 203846 203858 364956 364957 13%nat 138%nat 56%nat 212%nat 130%nat 56%nat 132%nat 143%nat 133%nat 769%nat 1%nat 376%nat 1%nat 377%nat)
    (Port 203875 203881 203887 203893 203899 364958 364959 13%nat 139%nat 56%nat 213%nat 130%nat 57%nat 132%nat 144%nat 133%nat 770%nat 1%nat 378%nat 1%nat 379%nat).
Lemma checked4 : wired slot4.
Proof. check_lane. Qed.
Definition slot5 := Pair 232343 846%nat 377%nat
    (Bank [Tap 358726 32 None 130%nat 58%nat; Tap 358277 32 None 130%nat 51%nat; Tap 357847 32 None 130%nat 50%nat; Tap 357427 32 None 130%nat 49%nat; Tap 357005 32 None 130%nat 48%nat; Tap 356578 32 None 130%nat 47%nat; Tap 356126 32 None 130%nat 46%nat; Tap 355676 32 None 130%nat 45%nat]
          [Tap 355224 32 None 130%nat 44%nat; Tap 354774 32 None 130%nat 43%nat; Tap 354336 32 None 130%nat 42%nat; Tap 353917 32 None 130%nat 41%nat; Tap 353473 32 None 130%nat 40%nat; Tap 353067 32 None 130%nat 39%nat; Tap 352641 32 None 130%nat 38%nat; Tap 352215 32 None 130%nat 37%nat]
          [Tap 351765 32 None 130%nat 36%nat; Tap 351317 32 None 130%nat 35%nat; Tap 350859 32 None 130%nat 34%nat; Tap 350406 32 None 130%nat 33%nat; Tap 349963 32 None 130%nat 32%nat; Tap 349520 32 None 130%nat 31%nat; Tap 349078 32 None 130%nat 30%nat; Tap 348677 32 None 130%nat 29%nat]
          [Tap 348270 32 None 130%nat 28%nat; Tap 347852 32 None 130%nat 27%nat; Tap 347401 32 None 130%nat 26%nat; Tap 346950 32 None 130%nat 25%nat; Tap 346506 32 None 130%nat 24%nat; Tap 346047 32 None 130%nat 23%nat; Tap 345593 32 None 130%nat 22%nat; Tap 345151 32 None 130%nat 21%nat])
    (Port 204727 204735 204746 204757 204768 364970 364971 13%nat 140%nat 56%nat 214%nat 132%nat 145%nat 133%nat 771%nat 156%nat 482%nat 1%nat 382%nat 1%nat 383%nat)
    (Port 204789 204799 204804 204810 204816 364972 364973 13%nat 141%nat 56%nat 215%nat 132%nat 146%nat 133%nat 772%nat 156%nat 483%nat 1%nat 384%nat 1%nat 385%nat).
Lemma checked5 : wired slot5.
Proof. check_lane. Qed.
Definition slot6 := Pair 232378 846%nat 412%nat
    (Bank [Tap 358724 32 None 132%nat 147%nat; Tap 358276 32 None 132%nat 140%nat; Tap 357846 32 None 132%nat 139%nat; Tap 357426 32 None 132%nat 138%nat; Tap 357004 32 None 132%nat 137%nat; Tap 356577 32 None 132%nat 136%nat; Tap 356125 32 None 132%nat 135%nat; Tap 355675 32 None 132%nat 134%nat]
          [Tap 355223 32 None 132%nat 133%nat; Tap 354773 32 None 132%nat 132%nat; Tap 354335 32 None 132%nat 131%nat; Tap 353916 32 None 132%nat 130%nat; Tap 353472 32 None 132%nat 129%nat; Tap 353065 32 None 132%nat 128%nat; Tap 352640 32 None 132%nat 127%nat; Tap 352213 32 None 132%nat 126%nat]
          [Tap 351764 32 None 132%nat 125%nat; Tap 351316 32 None 132%nat 124%nat; Tap 350858 32 None 132%nat 123%nat; Tap 350405 32 None 132%nat 122%nat; Tap 349961 32 None 132%nat 121%nat; Tap 349519 32 None 132%nat 120%nat; Tap 349077 32 None 132%nat 119%nat; Tap 348676 32 None 132%nat 118%nat]
          [Tap 348269 32 None 132%nat 117%nat; Tap 347851 32 None 132%nat 116%nat; Tap 347400 32 None 132%nat 115%nat; Tap 346948 32 None 132%nat 114%nat; Tap 346505 32 None 132%nat 113%nat; Tap 346046 32 None 132%nat 112%nat; Tap 345592 32 None 132%nat 111%nat; Tap 345150 32 None 132%nat 110%nat])
    (Port 205632 205633 205639 205649 205655 364982 364983 13%nat 142%nat 56%nat 216%nat 133%nat 773%nat 156%nat 484%nat 158%nat 194%nat 1%nat 386%nat 1%nat 387%nat)
    (Port 205659 205664 205675 205679 205681 364984 364985 13%nat 143%nat 56%nat 217%nat 133%nat 774%nat 156%nat 485%nat 158%nat 195%nat 1%nat 388%nat 1%nat 389%nat).
Lemma checked6 : wired slot6.
Proof. check_lane. Qed.
Definition slot7 := Pair 232413 846%nat 447%nat
    (Bank [Tap 358723 32 None 133%nat 775%nat; Tap 358275 32 None 133%nat 768%nat; Tap 357845 32 None 133%nat 767%nat; Tap 357425 32 None 133%nat 766%nat; Tap 357003 32 None 133%nat 765%nat; Tap 356576 32 None 133%nat 764%nat; Tap 356124 32 None 133%nat 763%nat; Tap 355674 32 None 133%nat 762%nat]
          [Tap 355222 32 None 133%nat 761%nat; Tap 354772 32 None 133%nat 760%nat; Tap 354334 32 None 133%nat 759%nat; Tap 353915 32 None 133%nat 758%nat; Tap 353471 32 None 133%nat 757%nat; Tap 353064 32 None 133%nat 756%nat; Tap 352639 32 None 133%nat 755%nat; Tap 352212 32 None 133%nat 754%nat]
          [Tap 351762 32 None 133%nat 753%nat; Tap 351315 32 None 133%nat 752%nat; Tap 350857 32 None 133%nat 751%nat; Tap 350404 32 None 133%nat 750%nat; Tap 349960 32 None 133%nat 749%nat; Tap 349518 32 None 133%nat 748%nat; Tap 349076 32 None 133%nat 747%nat; Tap 348675 32 None 133%nat 746%nat]
          [Tap 348268 32 None 133%nat 745%nat; Tap 347850 32 None 133%nat 744%nat; Tap 347399 32 None 133%nat 743%nat; Tap 346947 32 None 133%nat 742%nat; Tap 346504 32 None 133%nat 741%nat; Tap 346045 32 None 133%nat 740%nat; Tap 345591 32 None 133%nat 739%nat; Tap 345149 32 None 133%nat 738%nat])
    (Port 206173 206183 206189 206191 206194 364994 364995 13%nat 144%nat 56%nat 218%nat 156%nat 486%nat 158%nat 196%nat 160%nat 552%nat 1%nat 390%nat 1%nat 391%nat)
    (Port 206209 206213 206215 206220 206225 364996 364997 13%nat 145%nat 56%nat 219%nat 156%nat 487%nat 158%nat 197%nat 160%nat 553%nat 1%nat 392%nat 1%nat 393%nat).
Lemma checked7 : wired slot7.
Proof. check_lane. Qed.
Definition lane_at i := match i with
  | 0%nat => slot0
  | 1%nat => slot1
  | 2%nat => slot2
  | 3%nat => slot3
  | 4%nat => slot4
  | 5%nat => slot5
  | 6%nat => slot6
  | _ => slot7 end.
Lemma checked i : (i < 8)%nat -> wired (lane_at i).
Proof.
  destruct i; [intro;exact checked0|].
  destruct i; [intro;exact checked1|].
  destruct i; [intro;exact checked2|].
  destruct i; [intro;exact checked3|].
  destruct i; [intro;exact checked4|].
  destruct i; [intro;exact checked5|].
  destruct i; [intro;exact checked6|].
  intro. exact checked7.
Qed.
Definition zero i := match i with
  | 0%nat => 234164
  | 1%nat => 358730
  | 2%nat => 358729
  | 3%nat => 358728
  | 4%nat => 358727
  | 5%nat => 358726
  | 6%nat => 358724
  | _ => 358723 end.

Definition bank_read st i r := nth (Z.to_nat r) (words st (rows (lane_at i))) 0.
Lemma zero_entry st i : (i<8)%nat -> bank_read st i 0 = word st (zero i).
Proof. do 8 (destruct i; [intros;reflexivity|]). lia. Qed.

Lemma ports st i : (i<8)%nat ->
  source st i instruction = word st (inst (lane_at i)) /\
  source st i rs1_data = word st (data (lhs (lane_at i))) /\
  source st i rs2_data = word st (data (rhs (lane_at i))).
Proof. do 8 (destruct i; [intros;repeat split|]). lia. Qed.

Lemma reads d st i : observed d st -> routed d st -> (i<8)%nat ->
  source st i rs1_data = bank_read st i (bitSlice (source st i instruction) 15 20) /\
  source st i rs2_data = bank_read st i (bitSlice (source st i instruction) 20 25).
Proof.
  intros H U I. destruct (ports st i I) as [A [B C]].
  destruct (checked i I) as (T & P & Q & X & Y). rewrite A,B,C.
  split; [exact (access _ _ H _ _ _ _ _ _ U T X P)|exact (access _ _ H _ _ _ _ _ _ U T Y Q)].
Qed.
End ReadLanes.
