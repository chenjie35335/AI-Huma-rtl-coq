From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck HumaDutMatchFtqLogic
 HumaDutPtwNextOneHot HumaDutReclaim HumaDutPack.

Module NpcDeepLoadTlbOne.
Import ArbBus NpcBankCheck.
Definition bits0:= (Cat (Cat (Cat (Cat (Cat (Cat (Wire 1 (Tap 90352 1 None 570 823)) (Wire 1 (Tap 90348 1 None 570 822))) (Cat (Wire 1 (Tap 90343 1 None 570 821)) (Wire 1 (Tap 90338 1 None 570 820)))) (Cat (Cat (Wire 1 (Tap 90334 1 None 570 819)) (Wire 1 (Tap 90329 1 None 570 818))) (Cat (Wire 1 (Tap 90325 1 None 570 817)) (Wire 1 (Tap 90320 1 None 570 816))))) (Cat (Cat (Cat (Wire 1 (Tap 90316 1 None 570 815)) (Wire 1 (Tap 90311 1 None 570 814))) (Cat (Wire 1 (Tap 90307 1 None 570 813)) (Wire 1 (Tap 90302 1 None 570 812)))) (Cat (Cat (Wire 1 (Tap 90298 1 None 570 811)) (Wire 1 (Tap 90293 1 None 570 810))) (Cat (Wire 1 (Tap 90289 1 None 570 809)) (Wire 1 (Tap 90285 1 None 570 808)))))) (Cat (Cat (Cat (Cat (Wire 1 (Tap 90280 1 None 570 807)) (Wire 1 (Tap 90276 1 None 570 806))) (Cat (Wire 1 (Tap 90271 1 None 570 805)) (Wire 1 (Tap 90267 1 None 570 804)))) (Cat (Cat (Wire 1 (Tap 90263 1 None 570 803)) (Wire 1 (Tap 90258 1 None 570 802))) (Cat (Wire 1 (Tap 90254 1 None 570 801)) (Wire 1 (Tap 90249 1 None 570 800))))) (Cat (Cat (Cat (Wire 1 (Tap 90245 1 None 570 799)) (Wire 1 (Tap 90241 1 None 570 798))) (Cat (Wire 1 (Tap 90236 1 None 570 797)) (Wire 1 (Tap 90232 1 None 570 796)))) (Cat (Cat (Wire 1 (Tap 90227 1 None 570 795)) (Wire 1 (Tap 90223 1 None 570 794))) (Cat (Wire 1 (Tap 90218 1 None 570 793)) (Wire 1 (Tap 90214 1 None 570 792))))))) (Cat (Cat (Cat (Cat (Cat (Wire 1 (Tap 90209 1 None 570 791)) (Wire 1 (Tap 90205 1 None 570 790))) (Cat (Wire 1 (Tap 90200 1 None 570 789)) (Wire 1 (Tap 90196 1 None 570 788)))) (Cat (Cat (Wire 1 (Tap 90192 1 None 570 787)) (Wire 1 (Tap 90187 1 None 570 786))) (Cat (Wire 1 (Tap 90183 1 None 570 785)) (Wire 1 (Tap 90178 1 None 570 784))))) (Cat (Cat (Cat (Wire 1 (Tap 90174 1 None 570 783)) (Wire 1 (Tap 90169 1 None 570 782))) (Cat (Wire 1 (Tap 90165 1 None 570 781)) (Wire 1 (Tap 90160 1 None 570 780)))) (Cat (Cat (Wire 1 (Tap 90156 1 None 570 779)) (Wire 1 (Tap 90151 1 None 570 778))) (Cat (Wire 1 (Tap 90147 1 None 570 777)) (Wire 1 (Tap 90143 1 None 570 776)))))) (Cat (Cat (Cat (Cat (Wire 1 (Tap 90138 1 None 570 775)) (Wire 1 (Tap 90134 1 None 570 774))) (Cat (Wire 1 (Tap 90129 1 None 570 773)) (Wire 1 (Tap 90125 1 None 570 772)))) (Cat (Cat (Wire 1 (Tap 90120 1 None 570 771)) (Wire 1 (Tap 90115 1 None 570 770))) (Cat (Wire 1 (Tap 90110 1 None 570 769)) (Wire 1 (Tap 90106 1 None 570 768))))) (Cat (Cat (Cat (Wire 1 (Tap 90102 1 None 570 767)) (Wire 1 (Tap 90097 1 None 570 766))) (Cat (Wire 1 (Tap 90093 1 None 570 765)) (Wire 1 (Tap 90089 1 None 570 764)))) (Cat (Cat (Wire 1 (Tap 90085 1 None 570 763)) (Wire 1 (Tap 90080 1 None 570 762))) (Cat (Wire 1 (Tap 90076 1 None 570 761)) (Wire 1 (Tap 90071 1 None 570 760)))))))) .
Definition bits1:= (Cat (Cat (Cat (Cat (Cat (Cat (Wire 1 (Tap 90898 1 None 571 352)) (Wire 1 (Tap 90894 1 None 571 351))) (Cat (Wire 1 (Tap 90889 1 None 571 350)) (Wire 1 (Tap 90885 1 None 571 349)))) (Cat (Cat (Wire 1 (Tap 90880 1 None 571 348)) (Wire 1 (Tap 90876 1 None 571 347))) (Cat (Wire 1 (Tap 90870 1 None 571 346)) (Wire 1 (Tap 90866 1 None 571 345))))) (Cat (Cat (Cat (Wire 1 (Tap 90861 1 None 571 344)) (Wire 1 (Tap 90857 1 None 571 343))) (Cat (Wire 1 (Tap 90852 1 None 571 342)) (Wire 1 (Tap 90848 1 None 571 341)))) (Cat (Cat (Wire 1 (Tap 90843 1 None 571 340)) (Wire 1 (Tap 90839 1 None 571 339))) (Cat (Wire 1 (Tap 90834 1 None 571 338)) (Wire 1 (Tap 90830 1 None 571 337)))))) (Cat (Cat (Cat (Cat (Wire 1 (Tap 90824 1 None 571 336)) (Wire 1 (Tap 90820 1 None 571 335))) (Cat (Wire 1 (Tap 90815 1 None 571 334)) (Wire 1 (Tap 90811 1 None 571 333)))) (Cat (Cat (Wire 1 (Tap 90806 1 None 571 332)) (Wire 1 (Tap 90802 1 None 571 331))) (Cat (Wire 1 (Tap 90797 1 None 571 330)) (Wire 1 (Tap 90793 1 None 571 329))))) (Cat (Cat (Cat (Wire 1 (Tap 90788 1 None 571 328)) (Wire 1 (Tap 90784 1 None 571 327))) (Cat (Wire 1 (Tap 90779 1 None 571 326)) (Wire 1 (Tap 90775 1 None 571 325)))) (Cat (Cat (Wire 1 (Tap 90770 1 None 571 324)) (Wire 1 (Tap 90766 1 None 571 323))) (Cat (Wire 1 (Tap 90761 1 None 571 322)) (Wire 1 (Tap 90757 1 None 571 321))))))) (Cat (Cat (Cat (Cat (Cat (Wire 1 (Tap 90752 1 None 571 320)) (Wire 1 (Tap 90748 1 None 571 319))) (Cat (Wire 1 (Tap 90743 1 None 571 318)) (Wire 1 (Tap 90739 1 None 571 317)))) (Cat (Cat (Wire 1 (Tap 90735 1 None 571 316)) (Wire 1 (Tap 90730 1 None 571 315))) (Cat (Wire 1 (Tap 90725 1 None 571 314)) (Wire 1 (Tap 90721 1 None 571 313))))) (Cat (Cat (Cat (Wire 1 (Tap 90716 1 None 571 312)) (Wire 1 (Tap 90712 1 None 571 311))) (Cat (Wire 1 (Tap 90707 1 None 571 310)) (Wire 1 (Tap 90702 1 None 571 309)))) (Cat (Cat (Wire 1 (Tap 90698 1 None 571 308)) (Wire 1 (Tap 90693 1 None 571 307))) (Cat (Wire 1 (Tap 90688 1 None 571 306)) (Wire 1 (Tap 90683 1 None 571 305)))))) (Cat (Cat (Cat (Cat (Wire 1 (Tap 90679 1 None 571 304)) (Wire 1 (Tap 90674 1 None 571 303))) (Cat (Wire 1 (Tap 90670 1 None 571 302)) (Wire 1 (Tap 90665 1 None 571 301)))) (Cat (Cat (Wire 1 (Tap 90661 1 None 571 300)) (Wire 1 (Tap 90656 1 None 571 299))) (Cat (Wire 1 (Tap 90652 1 None 571 298)) (Wire 1 (Tap 90648 1 None 571 297))))) (Cat (Cat (Cat (Wire 1 (Tap 90642 1 None 571 296)) (Wire 1 (Tap 90638 1 None 571 295))) (Cat (Wire 1 (Tap 90633 1 None 571 294)) (Wire 1 (Tap 90629 1 None 571 293)))) (Cat (Cat (Wire 1 (Tap 90625 1 None 571 292)) (Wire 1 (Tap 90620 1 None 571 291))) (Cat (Wire 1 (Tap 90616 1 None 571 290)) (Wire 1 (Tap 90611 1 None 571 289)))))))) .
Definition bits2:= (Cat (Cat (Cat (Cat (Cat (Cat (Wire 1 (Tap 91447 1 None 571 549)) (Wire 1 (Tap 91442 1 None 571 548))) (Cat (Wire 1 (Tap 91438 1 None 571 547)) (Wire 1 (Tap 91434 1 None 571 546)))) (Cat (Cat (Wire 1 (Tap 91429 1 None 571 545)) (Wire 1 (Tap 91425 1 None 571 544))) (Cat (Wire 1 (Tap 91421 1 None 571 543)) (Wire 1 (Tap 91416 1 None 571 542))))) (Cat (Cat (Cat (Wire 1 (Tap 91412 1 None 571 541)) (Wire 1 (Tap 91406 1 None 571 540))) (Cat (Wire 1 (Tap 91402 1 None 571 539)) (Wire 1 (Tap 91397 1 None 571 538)))) (Cat (Cat (Wire 1 (Tap 91393 1 None 571 537)) (Wire 1 (Tap 91388 1 None 571 536))) (Cat (Wire 1 (Tap 91384 1 None 571 535)) (Wire 1 (Tap 91379 1 None 571 534)))))) (Cat (Cat (Cat (Cat (Wire 1 (Tap 91375 1 None 571 533)) (Wire 1 (Tap 91370 1 None 571 532))) (Cat (Wire 1 (Tap 91366 1 None 571 531)) (Wire 1 (Tap 91360 1 None 571 530)))) (Cat (Cat (Wire 1 (Tap 91356 1 None 571 529)) (Wire 1 (Tap 91351 1 None 571 528))) (Cat (Wire 1 (Tap 91347 1 None 571 527)) (Wire 1 (Tap 91342 1 None 571 526))))) (Cat (Cat (Cat (Wire 1 (Tap 91338 1 None 571 525)) (Wire 1 (Tap 91333 1 None 571 524))) (Cat (Wire 1 (Tap 91329 1 None 571 523)) (Wire 1 (Tap 91324 1 None 571 522)))) (Cat (Cat (Wire 1 (Tap 91320 1 None 571 521)) (Wire 1 (Tap 91315 1 None 571 520))) (Cat (Wire 1 (Tap 91311 1 None 571 519)) (Wire 1 (Tap 91306 1 None 571 518))))))) (Cat (Cat (Cat (Cat (Cat (Wire 1 (Tap 91302 1 None 571 517)) (Wire 1 (Tap 91297 1 None 571 516))) (Cat (Wire 1 (Tap 91293 1 None 571 515)) (Wire 1 (Tap 91288 1 None 571 514)))) (Cat (Cat (Wire 1 (Tap 91284 1 None 571 513)) (Wire 1 (Tap 91279 1 None 571 512))) (Cat (Wire 1 (Tap 91275 1 None 571 511)) (Wire 1 (Tap 91270 1 None 571 510))))) (Cat (Cat (Cat (Wire 1 (Tap 91266 1 None 571 509)) (Wire 1 (Tap 91261 1 None 571 508))) (Cat (Wire 1 (Tap 91257 1 None 571 507)) (Wire 1 (Tap 91252 1 None 571 506)))) (Cat (Cat (Wire 1 (Tap 91248 1 None 571 505)) (Wire 1 (Tap 91243 1 None 571 504))) (Cat (Wire 1 (Tap 91239 1 None 571 503)) (Wire 1 (Tap 91234 1 None 571 502)))))) (Cat (Cat (Cat (Cat (Wire 1 (Tap 91230 1 None 571 501)) (Wire 1 (Tap 91224 1 None 571 500))) (Cat (Wire 1 (Tap 91220 1 None 571 499)) (Wire 1 (Tap 91215 1 None 571 498)))) (Cat (Cat (Wire 1 (Tap 91211 1 None 571 497)) (Wire 1 (Tap 91206 1 None 571 496))) (Cat (Wire 1 (Tap 91202 1 None 571 495)) (Wire 1 (Tap 91197 1 None 571 494))))) (Cat (Cat (Cat (Wire 1 (Tap 91193 1 None 571 493)) (Wire 1 (Tap 91188 1 None 571 492))) (Cat (Wire 1 (Tap 91184 1 None 571 491)) (Wire 1 (Tap 91178 1 None 571 490)))) (Cat (Cat (Wire 1 (Tap 91174 1 None 571 489)) (Wire 1 (Tap 91169 1 None 571 488))) (Cat (Wire 1 (Tap 91165 1 None 571 487)) (Wire 1 (Tap 91160 1 None 571 486)))))))) .
Definition bits3:= (Cat (Cat (Cat (Cat (Cat (Cat (Wire 1 (Tap 91975 1 None 571 874)) (Wire 1 (Tap 91971 1 None 571 873))) (Cat (Wire 1 (Tap 91966 1 None 571 872)) (Wire 1 (Tap 91961 1 None 571 871)))) (Cat (Cat (Wire 1 (Tap 91957 1 None 571 870)) (Wire 1 (Tap 91952 1 None 571 869))) (Cat (Wire 1 (Tap 91948 1 None 571 868)) (Wire 1 (Tap 91944 1 None 571 867))))) (Cat (Cat (Cat (Wire 1 (Tap 91939 1 None 571 866)) (Wire 1 (Tap 91935 1 None 571 865))) (Cat (Wire 1 (Tap 91931 1 None 571 864)) (Wire 1 (Tap 91926 1 None 571 863)))) (Cat (Cat (Wire 1 (Tap 91922 1 None 571 862)) (Wire 1 (Tap 91917 1 None 571 861))) (Cat (Wire 1 (Tap 91912 1 None 571 860)) (Wire 1 (Tap 91908 1 None 571 859)))))) (Cat (Cat (Cat (Cat (Wire 1 (Tap 91904 1 None 571 858)) (Wire 1 (Tap 91899 1 None 571 857))) (Cat (Wire 1 (Tap 91895 1 None 571 856)) (Wire 1 (Tap 91891 1 None 571 855)))) (Cat (Cat (Wire 1 (Tap 91886 1 None 571 854)) (Wire 1 (Tap 91882 1 None 571 853))) (Cat (Wire 1 (Tap 91878 1 None 571 852)) (Wire 1 (Tap 91872 1 None 571 851))))) (Cat (Cat (Cat (Wire 1 (Tap 91868 1 None 571 850)) (Wire 1 (Tap 91864 1 None 571 849))) (Cat (Wire 1 (Tap 91859 1 None 571 848)) (Wire 1 (Tap 91855 1 None 571 847)))) (Cat (Cat (Wire 1 (Tap 91851 1 None 571 846)) (Wire 1 (Tap 91846 1 None 571 845))) (Cat (Wire 1 (Tap 91842 1 None 571 844)) (Wire 1 (Tap 91838 1 None 571 843))))))) (Cat (Cat (Cat (Cat (Cat (Wire 1 (Tap 91833 1 None 571 842)) (Wire 1 (Tap 91829 1 None 571 841))) (Cat (Wire 1 (Tap 91825 1 None 571 840)) (Wire 1 (Tap 91820 1 None 571 839)))) (Cat (Cat (Wire 1 (Tap 91816 1 None 571 838)) (Wire 1 (Tap 91812 1 None 571 837))) (Cat (Wire 1 (Tap 91807 1 None 571 836)) (Wire 1 (Tap 91803 1 None 571 835))))) (Cat (Cat (Cat (Wire 1 (Tap 91799 1 None 571 834)) (Wire 1 (Tap 91794 1 None 571 833))) (Cat (Wire 1 (Tap 91790 1 None 571 832)) (Wire 1 (Tap 91786 1 None 571 831)))) (Cat (Cat (Wire 1 (Tap 91781 1 None 571 830)) (Wire 1 (Tap 91777 1 None 571 829))) (Cat (Wire 1 (Tap 91773 1 None 571 828)) (Wire 1 (Tap 91768 1 None 571 827)))))) (Cat (Cat (Cat (Cat (Wire 1 (Tap 91764 1 None 571 826)) (Wire 1 (Tap 91760 1 None 571 825))) (Cat (Wire 1 (Tap 91755 1 None 571 824)) (Wire 1 (Tap 91751 1 None 571 823)))) (Cat (Cat (Wire 1 (Tap 91747 1 None 571 822)) (Wire 1 (Tap 91742 1 None 571 821))) (Cat (Wire 1 (Tap 91738 1 None 571 820)) (Wire 1 (Tap 91734 1 None 571 819))))) (Cat (Cat (Cat (Wire 1 (Tap 91729 1 None 571 818)) (Wire 1 (Tap 91725 1 None 571 817))) (Cat (Wire 1 (Tap 91721 1 None 571 816)) (Wire 1 (Tap 91716 1 None 571 815)))) (Cat (Cat (Wire 1 (Tap 91712 1 None 571 814)) (Wire 1 (Tap 91708 1 None 571 813))) (Cat (Wire 1 (Tap 91703 1 None 571 812)) (Wire 1 (Tap 91699 1 None 571 811)))))))) .
Definition pages:=[570;571;573;575;577;578]%nat.

Definition mask:=Eval vm_compute in map (fun n=>existsb (Nat.eqb n) pages) (seq 0 579).
Definition bits i:=if Nat.eqb i 0 then bits0 else if Nat.eqb i 1 then bits1 else if Nat.eqb i 2 then bits2 else bits3.
Definition neg i:=nth i [L 90353 573 414;L 90899 573 445;L 91448 573 450;L 91976 573 455] (L 0 0 0).
Definition inc i:=nth i [L 90354 575 308;L 90901 575 318;L 91449 575 322;L 91977 575 326] (L 0 0 0).
Definition out i:=nth i [L 90355 577 509;L 90902 577 645;L 91450 578 60;L 91978 578 190] (L 0 0 0).
Definition check f i:=
 busb f (bits i) && (width (bits i)=?64) &&
 drive f (neg i) 64 (VExprUniOp VUniNeg (RV.resize 64 (expr (bits i)))) &&
 drive f (inc i) 64 (VExprBinOp VBinAdd (op (neg i)) (RV.lit 64 1)) &&
 drive f (out i) 64 (VExprBinOp VBinBAnd (expr (bits i)) (op (inc i))).
Lemma checked:forallb (check (ResultCheck.cache mask)) (seq 0 4)=true.
Proof. vm_compute;reflexivity. Qed.

From Huma Require Import HumaNative.
Import Select MatchFtqBus.
Lemma data d st l:observed d st -> (l<4)%nat ->
 let x:=val st (bits l) in word st (id (out l))=Z.land x ((-x) mod 2^64).
Proof.
 intros H I x. pose proof (proj1 (forallb_forall _ _) checked l (proj2 (in_seq 4 0 l) ltac:(lia))) as V0.
 unfold check in V0. rewrite !andb_true_iff,Z.eqb_eq in V0. destruct V0 as [[[[F T] A] B] C].
 apply drive_ok in A,B,C. pose proof (ArbBus.evaluate _ _ _ H (bus_ok _ _ F)) as D.
 rewrite T in D. fold x in D. destruct D as [W V].
 assert (N:rd d st (id (neg l))=value 64 (2^64-1-x)).
 { apply (compute _ _ H _ _ _ _ _ _ A). apply Pack.resize_same;[lia|lia|].
    exact (proj2 (MatchFtqBus.invert d st 64 (RV.resize 64 (expr (bits l))) x
     (conj W (Pack.resize_same d st 64 (expr (bits l)) x ltac:(lia) W V)))). }
 assert (Y:good d st 64 (node (id (inc l))) ((-x) mod 2^64)).
 { assert (R:0<=(-x) mod 2^64<2^64) by (apply Z.mod_pos_bound;lia).
   split;[exact R|]. apply (compute _ _ H _ _ _ _ _ _ B).
   unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in N. rewrite N.
   change (value 64 (Z.land ((((2^64-1-x) mod 2^64+1) mod 2^64) mod 2^64) (Z.ones 64))=value 64 ((-x) mod 2^64)).
   rewrite Z.land_ones,!Z.mod_mod by lia. rewrite (Z.mod_small (2^64-1-x) (2^64)) by lia.
   replace (2^64-1-x+1) with (-x+1*2^64) by lia. rewrite Z.mod_add by lia. reflexivity. }
 exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ C ltac:(lia)
    (clear_bits _ _ 64 ltac:(lia) (expr (bits l)) _ _ _ (conj W V) Y))).
Qed.

Definition chosen st i q:=pick st 1 (ReadZero.t (out i) 64 q)=?1.
Lemma least d st i p q:observed d st -> (i<4)%nat -> 0<=p<q -> q<64 ->
 chosen st i q=true -> chosen st i p=false.
Proof.
 intros H I P Q. change ((bitSlice (word st (id(out i))) q (q+1)=?1)=true ->
 (bitSlice (word st (id(out i))) p (p+1)=?1)=false).
 rewrite !Reclaim.extract,(data _ _ _ H I),!Z.land_spec,Z.mod_pow2_bits_low by lia.
 rewrite andb_true_iff. intros [A B]. rewrite (PtwOneHot.least _ _ _ P A B). reflexivity.
Qed.
End NpcDeepLoadTlbOne.
