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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartHold HumaDutNpcDeepPartType.
From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck.
Module NpcDeepPartSlots.
Import ReadZero ArbBus NpcDeepPartHold.
Definition p0 := Path (L 16304 395 28) (L 52775 507 242) (L 52755 402 351) (L 52756 509 440) 81794 (L 52753 296 93) (L 52757 355 258) (L 52758 356 149) (L 52759 511 480) (L 329605 513 551) (L 236586 849 614) (L 53168 288 67) (L 52750 295 37) (L 52752 110 375) (L 52760 651 525) (L 236575 849 603) (L 329604 744 739)
   (Cat (Cat (Cat (Wire 32 (Tap 129207 32 None 419 811))
   (Wire 1 (Tap 129211 1 None 416 424)))
   (Cat (Wire 1 (Tap 129221 1 None 416 425))
   (Wire 32 (Tap 129231 32 None 415 30))))
   (Cat (Cat (Cat (Wire 7 (Tap 16304 165 (Some 158) 395 28))
   (Wire 32 (Tap 333944 32 None 650 789)))
   (Cat (Wire 32 (Tap 332044 32 None 650 807))
   (Zero 3)))
   (Cat (Cat (Wire 6 (Tap 16304 165 (Some 131) 395 28))
   (Wire 3 (Tap 16304 165 (Some 125) 395 28)))
   (Cat (Wire 82 (Tap 16304 165 (Some 38) 395 28))
   (Wire 26 (Tap 16304 165 (Some 0) 395 28))))))
   (Cat (Cat (Cat (Cat (Wire 32 (Tap 236576 32 None 849 604))
   (Wire 1 (Tap 236568 1 None 849 596)))
   (Cat (Wire 1 (Tap 236566 1 None 849 594))
   (Wire 32 (Tap 236567 32 None 849 595))))
   (Cat (Cat (Cat (Wire 7 (Tap 236561 7 None 849 589))
   (Wire 32 (Tap 236581 32 None 849 609)))
   (Cat (Wire 32 (Tap 236583 32 None 849 611))
   (Wire 1 (Tap 236562 1 None 849 590))))
   (Cat (Cat (Wire 1 (Tap 236563 1 None 849 591))
   (Wire 1 (Tap 236564 1 None 849 592)))
   (Cat (Wire 6 (Tap 236565 6 None 849 593))
   (Wire 1 (Tap 236572 1 None 849 600))))))
   (Cat (Cat (Cat (Cat (Wire 1 (Tap 236560 1 None 849 588))
   (Wire 1 (Tap 236579 1 None 849 607)))
   (Cat (Wire 1 (Tap 236580 1 None 849 608))
   (Wire 1 (Tap 236582 1 None 849 610))))
   (Cat (Cat (Wire 1 (Tap 236573 1 None 849 601))
   (Wire 3 (Tap 236569 3 None 849 597)))
   (Cat (Wire 7 (Tap 236570 7 None 849 598))
   (Wire 32 (Tap 236571 32 None 849 599)))))
   (Cat (Cat (Cat (Wire 5 (Tap 236558 5 None 849 586))
   (Wire 32 (Tap 236559 32 None 849 587)))
   (Cat (Wire 7 (Tap 236578 7 None 849 606))
   (Wire 6 (Tap 236585 6 None 849 613))))
   (Cat (Cat (Wire 1 (Tap 236584 1 None 849 612))
   (Wire 6 (Tap 236574 6 None 849 602)))
   (Cat (Wire 1 (Tap 236577 1 None 849 605))
   (Wire 5 (Tap 236575 5 None 849 603)))))))
   (Cat (Wire 199 (Tap 52760 257 (Some 58) 651 525))
   (Cat (Wire 32 (Tap 52761 32 None 743 659))
   (Wire 26 (Tap 52760 257 (Some 0) 651 525)))).
Definition p1 := Path (L 16304 395 28) (L 52775 507 242) (L 52776 402 353) (L 52777 509 441) 64 (L 52768 296 94) (L 52778 355 260) (L 52779 356 151) (L 52780 511 481) (L 329599 513 552) (L 236702 849 730) (L 53168 288 67) (L 52765 295 38) (L 52767 110 376) (L 52781 651 526) (L 236691 849 719) (L 329598 744 740)
   (Cat (Cat (Cat (Wire 32 (Tap 129207 32 None 419 811))
   (Wire 1 (Tap 129211 1 None 416 424)))
   (Cat (Wire 1 (Tap 129221 1 None 416 425))
   (Wire 32 (Tap 129231 32 None 415 30))))
   (Cat (Cat (Cat (Wire 7 (Tap 16304 165 (Some 158) 395 28))
   (Wire 32 (Tap 333944 32 None 650 789)))
   (Cat (Wire 32 (Tap 332044 32 None 650 807))
   (Zero 3)))
   (Cat (Cat (Wire 6 (Tap 16304 165 (Some 131) 395 28))
   (Wire 3 (Tap 16304 165 (Some 125) 395 28)))
   (Cat (Wire 82 (Tap 16304 165 (Some 38) 395 28))
   (Wire 26 (Tap 16304 165 (Some 0) 395 28))))))
   (Cat (Cat (Cat (Cat (Wire 32 (Tap 236692 32 None 849 720))
   (Wire 1 (Tap 236684 1 None 849 712)))
   (Cat (Wire 1 (Tap 236682 1 None 849 710))
   (Wire 32 (Tap 236683 32 None 849 711))))
   (Cat (Cat (Cat (Wire 7 (Tap 236677 7 None 849 705))
   (Wire 32 (Tap 236697 32 None 849 725)))
   (Cat (Wire 32 (Tap 236699 32 None 849 727))
   (Wire 1 (Tap 236678 1 None 849 706))))
   (Cat (Cat (Wire 1 (Tap 236679 1 None 849 707))
   (Wire 1 (Tap 236680 1 None 849 708)))
   (Cat (Wire 6 (Tap 236681 6 None 849 709))
   (Wire 1 (Tap 236688 1 None 849 716))))))
   (Cat (Cat (Cat (Cat (Wire 1 (Tap 236676 1 None 849 704))
   (Wire 1 (Tap 236695 1 None 849 723)))
   (Cat (Wire 1 (Tap 236696 1 None 849 724))
   (Wire 1 (Tap 236698 1 None 849 726))))
   (Cat (Cat (Wire 1 (Tap 236689 1 None 849 717))
   (Wire 3 (Tap 236685 3 None 849 713)))
   (Cat (Wire 7 (Tap 236686 7 None 849 714))
   (Wire 32 (Tap 236687 32 None 849 715)))))
   (Cat (Cat (Cat (Wire 5 (Tap 236674 5 None 849 702))
   (Wire 32 (Tap 236675 32 None 849 703)))
   (Cat (Wire 7 (Tap 236694 7 None 849 722))
   (Wire 6 (Tap 236701 6 None 849 729))))
   (Cat (Cat (Wire 1 (Tap 236700 1 None 849 728))
   (Wire 6 (Tap 236690 6 None 849 718)))
   (Cat (Wire 1 (Tap 236693 1 None 849 721))
   (Wire 5 (Tap 236691 5 None 849 719)))))))
   (Cat (Wire 199 (Tap 52781 257 (Some 58) 651 526))
   (Cat (Wire 32 (Tap 52782 32 None 743 660))
   (Wire 26 (Tap 52781 257 (Some 0) 651 526)))).
Definition p2 := Path (L 16463 418 14) (L 52811 507 278) (L 52812 419 718) (L 52813 509 757) 81794 (L 52804 296 96) (L 52814 339 155) (L 52815 343 6) (L 52816 511 520) (L 329588 513 589) (L 236760 849 788) (L 53168 288 67) (L 52801 295 40) (L 52803 110 378) (L 52817 651 528) (L 236749 849 777) (L 329585 744 742)
   (Cat (Cat (Cat (Wire 32 (Tap 129240 32 None 442 384))
   (Wire 1 (Tap 129296 1 None 436 338)))
   (Cat (Wire 1 (Tap 129335 1 None 436 339))
   (Wire 32 (Tap 129349 32 None 433 23))))
   (Cat (Cat (Cat (Wire 7 (Tap 16463 165 (Some 158) 418 14))
   (Wire 32 (Tap 333931 32 None 650 790)))
   (Cat (Wire 32 (Tap 331948 32 None 650 808))
   (Zero 3)))
   (Cat (Cat (Wire 6 (Tap 16463 165 (Some 131) 418 14))
   (Wire 3 (Tap 16463 165 (Some 125) 418 14)))
   (Cat (Wire 82 (Tap 16463 165 (Some 38) 418 14))
   (Wire 26 (Tap 16463 165 (Some 0) 418 14))))))
   (Cat (Cat (Cat (Cat (Wire 32 (Tap 236750 32 None 849 778))
   (Wire 1 (Tap 236742 1 None 849 770)))
   (Cat (Wire 1 (Tap 236740 1 None 849 768))
   (Wire 32 (Tap 236741 32 None 849 769))))
   (Cat (Cat (Cat (Wire 7 (Tap 236735 7 None 849 763))
   (Wire 32 (Tap 236755 32 None 849 783)))
   (Cat (Wire 32 (Tap 236757 32 None 849 785))
   (Wire 1 (Tap 236736 1 None 849 764))))
   (Cat (Cat (Wire 1 (Tap 236737 1 None 849 765))
   (Wire 1 (Tap 236738 1 None 849 766)))
   (Cat (Wire 6 (Tap 236739 6 None 849 767))
   (Wire 1 (Tap 236746 1 None 849 774))))))
   (Cat (Cat (Cat (Cat (Wire 1 (Tap 236734 1 None 849 762))
   (Wire 1 (Tap 236753 1 None 849 781)))
   (Cat (Wire 1 (Tap 236754 1 None 849 782))
   (Wire 1 (Tap 236756 1 None 849 784))))
   (Cat (Cat (Wire 1 (Tap 236747 1 None 849 775))
   (Wire 3 (Tap 236743 3 None 849 771)))
   (Cat (Wire 7 (Tap 236744 7 None 849 772))
   (Wire 32 (Tap 236745 32 None 849 773)))))
   (Cat (Cat (Cat (Wire 5 (Tap 236732 5 None 849 760))
   (Wire 32 (Tap 236733 32 None 849 761)))
   (Cat (Wire 7 (Tap 236752 7 None 849 780))
   (Wire 6 (Tap 236759 6 None 849 787))))
   (Cat (Cat (Wire 1 (Tap 236758 1 None 849 786))
   (Wire 6 (Tap 236748 6 None 849 776)))
   (Cat (Wire 1 (Tap 236751 1 None 849 779))
   (Wire 5 (Tap 236749 5 None 849 777)))))))
   (Cat (Wire 199 (Tap 52817 257 (Some 58) 651 528))
   (Cat (Wire 32 (Tap 52818 32 None 743 662))
   (Wire 26 (Tap 52817 257 (Some 0) 651 528)))).
Definition p3 := Path (L 16623 439 474) (L 52847 507 313) (L 52848 442 291) (L 52849 509 1071) 81794 (L 52840 296 98) (L 52850 355 263) (L 52851 356 154) (L 52852 511 554) (L 329575 513 623) (L 236818 849 846) (L 53168 288 67) (L 52837 295 42) (L 52839 110 380) (L 52853 651 530) (L 236807 849 835) (L 329574 744 744)
   (Cat (Cat (Cat (Wire 32 (Tap 129386 32 None 456 449))
   (Wire 1 (Tap 129409 1 None 452 643)))
   (Cat (Wire 1 (Tap 129424 1 None 452 644))
   (Wire 32 (Tap 129436 32 None 451 603))))
   (Cat (Cat (Cat (Wire 7 (Tap 16623 165 (Some 158) 439 474))
   (Wire 32 (Tap 333694 32 None 650 791)))
   (Cat (Wire 32 (Tap 331898 32 None 650 809))
   (Zero 3)))
   (Cat (Cat (Wire 6 (Tap 16623 165 (Some 131) 439 474))
   (Wire 3 (Tap 16623 165 (Some 125) 439 474)))
   (Cat (Wire 82 (Tap 16623 165 (Some 38) 439 474))
   (Wire 26 (Tap 16623 165 (Some 0) 439 474))))))
   (Cat (Cat (Cat (Cat (Wire 32 (Tap 236808 32 None 849 836))
   (Wire 1 (Tap 236800 1 None 849 828)))
   (Cat (Wire 1 (Tap 236798 1 None 849 826))
   (Wire 32 (Tap 236799 32 None 849 827))))
   (Cat (Cat (Cat (Wire 7 (Tap 236793 7 None 849 821))
   (Wire 32 (Tap 236813 32 None 849 841)))
   (Cat (Wire 32 (Tap 236815 32 None 849 843))
   (Wire 1 (Tap 236794 1 None 849 822))))
   (Cat (Cat (Wire 1 (Tap 236795 1 None 849 823))
   (Wire 1 (Tap 236796 1 None 849 824)))
   (Cat (Wire 6 (Tap 236797 6 None 849 825))
   (Wire 1 (Tap 236804 1 None 849 832))))))
   (Cat (Cat (Cat (Cat (Wire 1 (Tap 236792 1 None 849 820))
   (Wire 1 (Tap 236811 1 None 849 839)))
   (Cat (Wire 1 (Tap 236812 1 None 849 840))
   (Wire 1 (Tap 236814 1 None 849 842))))
   (Cat (Cat (Wire 1 (Tap 236805 1 None 849 833))
   (Wire 3 (Tap 236801 3 None 849 829)))
   (Cat (Wire 7 (Tap 236802 7 None 849 830))
   (Wire 32 (Tap 236803 32 None 849 831)))))
   (Cat (Cat (Cat (Wire 5 (Tap 236790 5 None 849 818))
   (Wire 32 (Tap 236791 32 None 849 819)))
   (Cat (Wire 7 (Tap 236810 7 None 849 838))
   (Wire 6 (Tap 236817 6 None 849 845))))
   (Cat (Cat (Wire 1 (Tap 236816 1 None 849 844))
   (Wire 6 (Tap 236806 6 None 849 834)))
   (Cat (Wire 1 (Tap 236809 1 None 849 837))
   (Wire 5 (Tap 236807 5 None 849 835)))))))
   (Cat (Wire 199 (Tap 52853 257 (Some 58) 651 530))
   (Cat (Wire 32 (Tap 52854 32 None 743 664))
   (Wire 26 (Tap 52853 257 (Some 0) 651 530)))).
Definition p4 := Path (L 16780 454 354) (L 52884 507 348) (L 52885 456 356) (L 52886 510 79) 81794 (L 52877 296 100) (L 52887 339 160) (L 52888 343 11) (L 52889 511 588) (L 329564 513 657) (L 236876 849 904) (L 53168 288 67) (L 52873 295 44) (L 52876 110 382) (L 52890 651 532) (L 236865 849 893) (L 329563 744 746)
   (Cat (Cat (Cat (Wire 32 (Tap 129476 32 None 473 262))
   (Wire 1 (Tap 129495 1 None 466 682)))
   (Cat (Wire 1 (Tap 129521 1 None 466 683))
   (Wire 32 (Tap 129535 32 None 465 33))))
   (Cat (Cat (Cat (Wire 7 (Tap 16780 165 (Some 158) 454 354))
   (Wire 32 (Tap 333607 32 None 650 792)))
   (Cat (Wire 32 (Tap 331843 32 None 650 810))
   (Zero 3)))
   (Cat (Cat (Wire 6 (Tap 16780 165 (Some 131) 454 354))
   (Wire 3 (Tap 16780 165 (Some 125) 454 354)))
   (Cat (Wire 82 (Tap 16780 165 (Some 38) 454 354))
   (Wire 26 (Tap 16780 165 (Some 0) 454 354))))))
   (Cat (Cat (Cat (Cat (Wire 32 (Tap 236866 32 None 849 894))
   (Wire 1 (Tap 236858 1 None 849 886)))
   (Cat (Wire 1 (Tap 236856 1 None 849 884))
   (Wire 32 (Tap 236857 32 None 849 885))))
   (Cat (Cat (Cat (Wire 7 (Tap 236851 7 None 849 879))
   (Wire 32 (Tap 236871 32 None 849 899)))
   (Cat (Wire 32 (Tap 236873 32 None 849 901))
   (Wire 1 (Tap 236852 1 None 849 880))))
   (Cat (Cat (Wire 1 (Tap 236853 1 None 849 881))
   (Wire 1 (Tap 236854 1 None 849 882)))
   (Cat (Wire 6 (Tap 236855 6 None 849 883))
   (Wire 1 (Tap 236862 1 None 849 890))))))
   (Cat (Cat (Cat (Cat (Wire 1 (Tap 236850 1 None 849 878))
   (Wire 1 (Tap 236869 1 None 849 897)))
   (Cat (Wire 1 (Tap 236870 1 None 849 898))
   (Wire 1 (Tap 236872 1 None 849 900))))
   (Cat (Cat (Wire 1 (Tap 236863 1 None 849 891))
   (Wire 3 (Tap 236859 3 None 849 887)))
   (Cat (Wire 7 (Tap 236860 7 None 849 888))
   (Wire 32 (Tap 236861 32 None 849 889)))))
   (Cat (Cat (Cat (Wire 5 (Tap 236848 5 None 849 876))
   (Wire 32 (Tap 236849 32 None 849 877)))
   (Cat (Wire 7 (Tap 236868 7 None 849 896))
   (Wire 6 (Tap 236875 6 None 849 903))))
   (Cat (Cat (Wire 1 (Tap 236874 1 None 849 902))
   (Wire 6 (Tap 236864 6 None 849 892)))
   (Cat (Wire 1 (Tap 236867 1 None 849 895))
   (Wire 5 (Tap 236865 5 None 849 893)))))))
   (Cat (Wire 199 (Tap 52890 257 (Some 58) 651 532))
   (Cat (Wire 32 (Tap 52891 32 None 743 666))
   (Wire 26 (Tap 52890 257 (Some 0) 651 532)))).
Import NpcBankCheck.
Definition pages:= [110;288;295;296;339;343;355;356;395;402;415;416;418;419;433;436;439;442;451;452;454;456;465;466;473;507;509;510;511;513;650;651;743;744;849]%nat.
Definition mask := map (fun n=>existsb (Z.eqb (Z.of_nat n)) (map Z.of_nat pages)) (seq 0 850).
Definition latch_b (f:ResultCheck.lookup_fn) l w e :=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn j u true None x) => (j =? id l) && (u =? w) && ResultCheck.same x (RV.resize w e)
 | _ => false end.
Lemma latch_ok m l w x : latch_b (ResultCheck.cache m) l w (op x)=true -> saves l w x.
Proof.
 unfold latch_b,saves,op. rewrite ResultCheck.cache_ok.
 destruct (row_at cells _ _) as [[j u [] [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (ResultCheck.sound _ _ X).
Qed.
Definition circuit f p :=
 properb f 5 (kind p) && widthb f (ready p) 1 &&
 ((allowed p=?81794) || (allowed p=?64)) &&
 drive f (checked p) 1 (VExprBinOp VBinShr (RV.lit 32 (allowed p))
   (VExprBinOp VBinMul (tap_expr 5 (kind p)) (RV.lit 32 1))) &&
 drive f (push p) 1 (la (op (ready p)) (op (checked p))) &&
 widthb f (busy p) 1 &&
 drive f (hold p) 1 (la (op (act p)) (op (busy p))) &&
 drive f (pending p) 1 (VExprBinOp VBinLOr (op (hold p)) (op (push p))) &&
 drive f (gated p) 1 (keep 1 (op (pending p))) &&
 latch_b f (slot p) 1 (op (gated p)) && widthb f (slot p) 1 && widthb f (clear p) 1 &&
 drive f (live p) 1 (la (op (slot p)) (op (clear p))) && widthb f (enable p) 1 &&
 drive f (act p) 1 (la (op (live p)) (op (enable p))).
Lemma wiring m p : circuit (ResultCheck.cache m) p=true -> wired p.
Proof.
 unfold circuit,wired. rewrite !andb_true_iff,orb_true_iff,!Z.eqb_eq.
 intros [[[[[[[[[[[[[[A B] C] D] E] F] G] H] I] J] K] L] M] N] O].
 exact (conj (proper_ok _ _ _ A) (conj (width_ok _ _ _ B) (conj C (conj (drive_ok _ _ _ _ D) (conj (drive_ok _ _ _ _ E) (conj (width_ok _ _ _ F) (conj (drive_ok _ _ _ _ G) (conj (drive_ok _ _ _ _ H) (conj (drive_ok _ _ _ _ I) (conj (latch_ok _ _ _ _ J) (conj (width_ok _ _ _ K) (conj (width_ok _ _ _ L) (conj (drive_ok _ _ _ _ M) (conj (width_ok _ _ _ N) (drive_ok _ _ _ _ O))))))))))))))).
Qed.
Definition check f p :=
 circuit f p &&
 busb f (incoming p) && busb f (delayed p) && busb f (corrected p) &&
 drive f (packet p) 257 (VExprCond (op (push p)) (expr (incoming p)) (expr (delayed p))) &&
 drive f (load p) (width (corrected p)) (keep (width (corrected p)) (expr (corrected p))).
Lemma sound p : check (ResultCheck.cache mask) p=true ->
 width (incoming p)=257 /\ width (delayed p)=257 /\
 field (incoming p) 0 26 = Some (Some (kind p)) /\
 width (corrected p)=257 /\
 field (corrected p) 0 26 = Some (Some (t (packet p) 257 0)) /\
 Capture.ff 5 (NpcDeepPacket.whole (kind_ff p) 5) (t (load p) 257 0) /\
 field (delayed p) 0 5 = Some (Some (NpcDeepPacket.whole (kind_ff p) 5)) ->
 NpcDeepPartType.checked p.
Proof.
 unfold check. rewrite !andb_true_iff. intros [[[[[Z I] D] C] P] T] (A&B&E&F&G&H&J).
 exact (conj (wiring _ _ Z) (conj (bus_ok _ _ I) (conj (bus_ok _ _ D)
   (conj A (conj B (conj (drive_ok _ _ _ _ P) (conj E (conj (bus_ok _ _ C)
    (conj F (conj G (conj (drive_ok _ _ _ _ T) (conj H J)))))))))))).
Qed.
Lemma verified:forallb (check (ResultCheck.cache mask)) [p0;p1;p2;p3;p4]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma cert0: NpcDeepPartType.checked p0.
Proof.
 apply sound.
 - apply (proj1 (forallb_forall _ _) verified). left;reflexivity.
 - vm_compute;repeat constructor;discriminate.
Qed.
Lemma cert1: NpcDeepPartType.checked p1.
Proof.
 apply sound.
 - apply (proj1 (forallb_forall _ _) verified). right;left;reflexivity.
 - vm_compute;repeat constructor;discriminate.
Qed.
Lemma cert2: NpcDeepPartType.checked p2.
Proof.
 apply sound.
 - apply (proj1 (forallb_forall _ _) verified). right;right;left;reflexivity.
 - vm_compute;repeat constructor;discriminate.
Qed.
Lemma cert3: NpcDeepPartType.checked p3.
Proof.
 apply sound.
 - apply (proj1 (forallb_forall _ _) verified). right;right;right;left;reflexivity.
 - vm_compute;repeat constructor;discriminate.
Qed.
Lemma cert4: NpcDeepPartType.checked p4.
Proof.
 apply sound.
 - apply (proj1 (forallb_forall _ _) verified). right;right;right;right;left;reflexivity.
 - vm_compute;repeat constructor;discriminate.
Qed.
End NpcDeepPartSlots.
