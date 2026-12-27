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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMaskCore HumaDutExLoadTree HumaDutExLoadSteps HumaDutExLoadOrder
  HumaDutExLoadAudit HumaDutExLoadTimeline HumaDutExLoadLatest HumaDutExLoadLast
  HumaDutExLoadMux HumaDutExLoadPaths HumaDutExLoadResponse HumaDutExLoadPackets
  HumaDutExLoadFinal HumaDutExLoadQueue HumaDutExLoadObserver HumaDutExLoadWidth
  HumaDutExLoadArray HumaDutExLoadValue HumaStore.
From Huma Require Import HumaDutExLoadOrigin HumaDutExLoadFields HumaDutExLoadRetire HumaDutLoadHistory.
From Huma Require Import HumaDutMemReady HumaDutMemReadyFields HumaDutMemReadyLatest
  HumaDutMemReadyLoad HumaDutExLoadWitness HumaDutStq HumaDutContNextHistory.
From Huma Require Import HumaDutMemReadyReport HumaDutExLoadRob.
From Huma Require Import HumaDutExLoadPort HumaDutExLoadMeta HumaDutStqWrite HumaDutMemReadyIssued.
From Huma Require Import HumaDutExAluDecoderCheck HumaDutNpcNextCache HumaDutTapCheck.
Module MemReadySeen.
Import ExLoadTree ExLoadAudit MemReadyReport.
Record lane := Lane { ready:link; take:link; present:link }.
Definition lines := [
  Lane (L 175091 836 640) (L 325543 836 149) (L 232811 846 845);
  Lane (L 175119 836 633) (L 320041 836 143) (L 232833 846 867);
  Lane (L 175149 836 626) (L 314369 836 137) (L 232855 846 889);
  Lane (L 175175 836 619) (L 308632 836 131) (L 232877 846 911);
  Lane (L 175203 836 612) (L 303134 836 125) (L 232899 846 933);
  Lane (L 175230 836 605) (L 297730 836 119) (L 232921 846 955);
  Lane (L 175259 836 598) (L 292397 836 113) (L 232931 846 965);
  Lane (L 175286 836 591) (L 286978 836 107) (L 232933 846 967);
  Lane (L 175315 836 584) (L 281959 836 101) (L 232935 846 969);
  Lane (L 175343 836 577) (L 279296 836 95) (L 232937 846 971);
  Lane (L 175370 836 563) (L 274053 836 83) (L 232813 846 847);
  Lane (L 175399 836 556) (L 359697 836 77) (L 232815 846 849);
  Lane (L 175426 836 549) (L 355378 836 71) (L 232817 846 851);
  Lane (L 175454 836 542) (L 350953 836 65) (L 232819 846 853);
  Lane (L 175482 836 535) (L 346530 836 59) (L 232821 846 855);
  Lane (L 175510 836 528) (L 342127 836 53) (L 232823 846 857);
  Lane (L 175537 836 521) (L 301520 836 47) (L 232825 846 859);
  Lane (L 175564 836 514) (L 345211 836 41) (L 232827 846 861);
  Lane (L 175594 836 507) (L 335023 836 35) (L 232829 846 863);
  Lane (L 175625 836 500) (L 334568 836 29) (L 232831 846 865);
  Lane (L 175653 836 486) (L 333654 836 17) (L 232835 846 869);
  Lane (L 175680 836 479) (L 333543 836 11) (L 232837 846 871);
  Lane (L 175708 836 472) (L 333500 836 5) (L 232839 846 873);
  Lane (L 175734 836 465) (L 333458 835 911) (L 232841 846 875);
  Lane (L 175765 836 458) (L 332989 835 905) (L 232843 846 877);
  Lane (L 175796 836 451) (L 332947 835 899) (L 232845 846 879);
  Lane (L 175824 836 444) (L 332907 835 893) (L 232847 846 881);
  Lane (L 175851 836 437) (L 332865 835 887) (L 232849 846 883);
  Lane (L 175878 836 430) (L 332823 835 881) (L 232851 846 885);
  Lane (L 175905 836 423) (L 332658 835 875) (L 232853 846 887);
  Lane (L 175936 836 409) (L 332424 835 863) (L 232857 846 891);
  Lane (L 175967 836 402) (L 332287 835 857) (L 232859 846 893);
  Lane (L 175994 836 395) (L 332145 835 851) (L 232861 846 895);
  Lane (L 176021 836 388) (L 332100 835 845) (L 232863 846 897);
  Lane (L 176049 836 381) (L 332052 835 839) (L 232865 846 899);
  Lane (L 176076 836 374) (L 332004 835 833) (L 232867 846 901);
  Lane (L 176107 836 367) (L 331906 835 827) (L 232869 846 903);
  Lane (L 176137 836 360) (L 331858 835 821) (L 232871 846 905);
  Lane (L 176163 836 353) (L 331805 835 815) (L 232873 846 907);
  Lane (L 176190 836 346) (L 331763 835 809) (L 232875 846 909);
  Lane (L 176217 836 332) (L 331714 835 797) (L 232879 846 913);
  Lane (L 176245 836 325) (L 331668 835 791) (L 232881 846 915);
  Lane (L 176277 836 318) (L 331625 835 785) (L 232883 846 917);
  Lane (L 176306 836 297) (L 331579 835 767) (L 232885 846 919);
  Lane (L 176333 836 283) (L 331534 835 755) (L 232887 846 921);
  Lane (L 176362 836 276) (L 331493 835 749) (L 232889 846 923);
  Lane (L 176389 836 269) (L 331448 835 743) (L 232891 846 925);
  Lane (L 176417 836 262) (L 331217 835 737) (L 232893 846 927);
  Lane (L 176448 836 255) (L 331045 835 731) (L 232895 846 929);
  Lane (L 176476 836 248) (L 330996 835 725) (L 232897 846 931);
  Lane (L 176504 836 234) (L 330950 835 713) (L 232901 846 935);
  Lane (L 176532 836 227) (L 330872 835 707) (L 232903 846 937);
  Lane (L 176559 836 220) (L 330825 835 701) (L 232905 846 939);
  Lane (L 176588 836 213) (L 330747 835 695) (L 232907 846 941);
  Lane (L 176619 836 206) (L 330703 835 689) (L 232909 846 943);
  Lane (L 176646 836 647) (L 330630 836 155) (L 232911 846 945);
  Lane (L 176675 836 570) (L 330532 836 89) (L 232913 846 947);
  Lane (L 176703 836 493) (L 330422 836 23) (L 232915 846 949);
  Lane (L 176730 836 416) (L 330380 835 869) (L 232917 846 951);
  Lane (L 176760 836 339) (L 330327 835 803) (L 232919 846 953);
  Lane (L 176790 836 241) (L 330143 835 719) (L 232923 846 957);
  Lane (L 176817 836 290) (L 330101 835 761) (L 232925 846 959);
  Lane (L 176845 836 311) (L 329670 835 779) (L 232927 846 961);
  Lane (L 176878 836 304) (L 329625 835 773) (L 232929 846 963)].
Definition at_slot q:= nth (Z.to_nat q) lines (Lane (L 175091 836 640) (L 325543 836 149) (L 232811 846 845)).
Definition source_tap q := ExLoadMux.direct (ready (at_slot q)) 1.
Fixpoint tree n j := match n with
  | O => ArbBus.Wire 1 (source_tap j)
  | S k => ArbBus.Cat (tree k (j+2^Z.of_nat k)) (tree k j)
  end.
Definition bitmap := Eval vm_compute in tree 6 0.
Definition valid q :=
  let p:=at_slot q in
  atwidth (take p) 1 /\ atwidth (present p) 1 /\
  drives (ready p) 1 (VExprBinOp VBinLOr (op (take p)) (op (present p))) /\
  ArbBus.field bitmap q 1=Some (Some (source_tap q)).
(* All 64 lanes draw from the same three decoded pages. Share the
   page lookups and keep the bitmap placement check independent. *)
Definition lane_ok c i :=
  let p:=at_slot (Z.of_nat i) in
  NpcNextCache.widthb c (take p) 1 && NpcNextCache.widthb c (present p) 1 &&
  ExAluDecoderCheck.check_bit c (ready p)
    (VExprBinOp VBinLOr (op (take p)) (op (present p))).
Definition placed i :=
  let q:=Z.of_nat i in TapCheck.placed bitmap q 1 (source_tap q).
Lemma lanes c xs :
  NpcNextCache.coherent c cells -> forallb (lane_ok c) xs = true ->
  forallb placed xs=true ->
  fold_right (fun i P => valid (Z.of_nat i) /\ P) True xs.
Proof.
  intro C. induction xs as [|i xs IH];[intros;exact I|].
  cbn [fold_right forallb]. rewrite andb_true_iff. intros [A B] K. apply andb_true_iff in K as [E T].
  split;[|exact (IH B T)]. unfold lane_ok in A. rewrite !andb_true_iff in A.
  destruct A as [[U V] W]. exact (conj (NpcNextCache.width_ok _ C _ _ U)
    (conj (NpcNextCache.width_ok _ C _ _ V)
      (conj (ExAluDecoderCheck.bit_ok _ C _ _ W) (TapCheck.placement _ _ _ _ E)))).
Qed.
Lemma verified : fold_right (fun i P => valid (Z.of_nat i) /\ P) True (seq 0 64).
Proof.
  refine (lanes _ _ (NpcNextCache.cache_ok
    (List.repeat false 835 ++ List.repeat true 2 ++ List.repeat false 9 ++ [true]) cells) _ _).
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.
Lemma wired q : 0<=q<64 -> valid q.
Proof.
  intro Q. assert (N : In (Z.to_nat q) (seq 0 64)) by (apply in_seq;lia).
  pose proof verified as C. revert N C. generalize (seq 0 64).
  induction l as [|n ns IH];[contradiction|]. intros [E|N] [P R].
  - rewrite E,Z2Nat.id in P by lia. exact P.
  - now apply IH.
Qed.
Lemma tree_ok n j : 0<=j -> j+2^Z.of_nat n<=64 ->
  ArbBus.valid (tree n j) /\ ArbBus.width (tree n j)=2^Z.of_nat n.
Proof.
  revert j. induction n as [|n IH];intros j J B.
  - change (j+1<=64) in B. destruct (wired j ltac:(lia)) as (_ & _ & W & _).
    split;[|reflexivity]. cbn [tree ArbBus.valid]. split;[lia|].
    split;[|reflexivity]. change (atwidth (ready (at_slot j)) 1).
    unfold atwidth,located. rewrite W. split;reflexivity.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in B |- * by lia.
    assert (P:0<2^Z.of_nat n) by (apply Z.pow_pos_nonneg;lia).
    destruct (IH (j+2^Z.of_nat n) ltac:(lia) ltac:(lia)) as [V X].
    destruct (IH j J ltac:(lia)) as [W Y].
    cbn [tree ArbBus.valid ArbBus.width]. rewrite X,Y.
    split;[split;[exact V|];split;[exact W|]|];lia.
Qed.
Lemma correct : ArbBus.valid bitmap.
Proof. exact (proj1 (tree_ok 6 0 ltac:(lia) ltac:(vm_compute;discriminate))). Qed.
Lemma width : ArbBus.width bitmap=64.
Proof. vm_compute;reflexivity. Qed.
Definition index b := ExLoadPort.addr (ExLoadWidth.observed_entry (meta b)).
Definition shifted b := VExprBinOp VBinShr (ArbBus.expr bitmap)
  (VExprBinOp VBinMul (op (index b)) (RV.num 1)).
Definition paths b r :=
  cert b r /\ atwidth (index b) 6 /\
  ExLoadMeta.wired (ExLoadWidth.observed_entry (meta b)) /\ drives (seen0 r) 1 (shifted b).
Definition routed p := match act p with
  | Clear _ => True
  | Write b => exists r, paths b r /\ ExLoadMask.address (selector p)=ExLoadMux.direct (index7 r) 7
  end.
Lemma metadata i : (i<4)%nat ->
  ExLoadMeta.wired (ExLoadWidth.observed_entry (h i)).
Proof.
  intro I.
  assert (M:In (h i) (map ExLoadObserver.history ExLoadObserver.paths)).
  { unfold h. apply in_map. apply nth_In. exact I. }
  pose proof ExLoadObserver.checks as C. revert M. generalize (h i).
  induction C;[contradiction|].
  intros x0 [E | N].
  - rewrite <- E. exact (proj1 (proj2 (proj2 H))).
  - exact (IHC x0 N).
Qed.
Lemma routes : Forall routed operations.
Proof.
  do 8 (constructor;[exact I|]).
  constructor. { exists (Wires (L 176947 837 236) (L 176948 837 610) (L 176949 502 509) (L 176950 838 118) (L 176951 503 29) (L 282507 502 505)). split.
    - unfold paths. split; [vm_compute;repeat constructor;discriminate|].
      split;[vm_compute;repeat constructor;discriminate|]. split; [exact (metadata 0 ltac:(lia))|vm_compute;reflexivity].
    - reflexivity. }
  constructor. { exists (Wires (L 176927 837 235) (L 176928 837 609) (L 176930 502 524) (L 176931 838 117) (L 176932 503 168) (L 282531 502 520)). split.
    - unfold paths. split; [vm_compute;repeat constructor;discriminate|].
      split;[vm_compute;repeat constructor;discriminate|]. split; [exact (metadata 1 ltac:(lia))|vm_compute;reflexivity].
    - reflexivity. }
  constructor. { exists (Wires (L 176908 837 234) (L 176909 837 608) (L 176910 502 539) (L 176911 838 116) (L 176912 503 307) (L 282557 502 535)). split.
    - unfold paths. split; [vm_compute;repeat constructor;discriminate|].
      split;[vm_compute;repeat constructor;discriminate|]. split; [exact (metadata 2 ltac:(lia))|vm_compute;reflexivity].
    - reflexivity. }
  constructor. { exists (Wires (L 176891 837 233) (L 176892 837 607) (L 176893 502 555) (L 176894 838 115) (L 176895 503 446) (L 282583 502 550)). split.
    - unfold paths. split; [vm_compute;repeat constructor;discriminate|].
      split;[vm_compute;repeat constructor;discriminate|]. split; [exact (metadata 3 ltac:(lia))|vm_compute;reflexivity].
    - reflexivity. }
  constructor.
Qed.
End MemReadySeen.
