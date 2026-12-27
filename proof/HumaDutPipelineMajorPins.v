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
From Huma Require Import HumaDutNpcNextDirect HumaDutNpcNextIndirect HumaDutNpcNextField HumaDutNpcNextImm
  HumaDutStatusBits HumaDutExMulProduct HumaDutLoadHistory HumaDutPclenDecode HumaDutPclenIdu HumaDutMatchDecodeBus.
From Huma Require Import HumaDutNpcDeepFormats HumaDutNpcDeepVector HumaDutArb HumaDutArbGate
  HumaDutStqFastTypeTree HumaDutStqFastTypePins HumaDutStqFastTypeGate HumaDutStqFastTypeEval
  HumaDutGprPositiveBit HumaDutMatchFtqLogic.
From Huma Require Import HumaDutNpcDeepDecode HumaDutNpcDeepPins HumaDutStqFastTypeAlu
 HumaDutSeqFetch HumaDutGprOpPins HumaDutGprPositiveOp HumaDutTrapLogic HumaDutGprPositivePins.
From Huma Require Import HumaDutCsrPathVector.
From Huma Require Import HumaDutReadTree HumaDutGprLastImmPins HumaDutCsrNormalImmediate HumaDutMatchExtract.
From Huma Require Import HumaDutCsrPathClass HumaDutCsrPathId.
From Huma Require Import HumaDutCsrPathClassRaw HumaDutGprPermitPins HumaDutGprPositivePins HumaDutGprPermitTree.
From Huma Require Import HumaDutCsrPathMark HumaDutPipelineSeipVector.
From Huma Require Import HumaDutPipelineIllegalBus HumaDutPipelineIllegalFlow HumaDutPipelineSeipKnownBus HumaDutRobFlags.
From Huma Require Import HumaDutWbRobMask HumaDutPipelineIllegalRaw HumaDutLoadAddress HumaDutStqFastTypeCert HumaDutGprPositiveBit.
Module PipelineMajorPins.
Import ReadZero StqFastTypeTree StqFastTypeGate StqFastTypeEval.
Fixpoint member v j :=
 match v with
 | Mask _ c g => Z.testbit c 8 && (id (pin g) =? j)
 | Union _ a b => member a j || member b j
 | _=>false end.
Lemma width q v : tree (row_at cells) q v -> atwidth (root v) 22.
Proof.
  destruct v;cbn [tree root];intros D;
    [|destruct D as (_&_&_&D)|destruct D as [_ [_ D]]];exact (width_of _ _ _ D).
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma set q v j : tree (row_at cells) q v -> member v j=true -> B j true ->
    Z.testbit (word st (id (root v))) 8=true.
Proof.
  induction v as [l c|l c g|l a A b D];cbn [member tree root].
  - discriminate.
  - intros (_&_&_&T) M R. rewrite andb_true_iff,Z.eqb_eq in M. destruct M as [F <-].
    assert (E:ev d st (spread (op (pin g))) = value 22 (Z.ones 22)).
    { unfold ev,spread,op,node,join,RV.cast. cbn [evalExpr sfbits].
      unfold PhysicalGuard.read in R. now rewrite R. }
    assert (G:good d st 22 (op l) (c mod 2^22)).
    { split;[apply Z.mod_pos_bound;lia|]. apply (compute _ _ H _ _ _ _ _ _ T).
      apply Pack.resize_same;[lia|apply Z.mod_pos_bound;lia|].
      unfold ev,band. cbn [evalExpr]. unfold ev in E. rewrite E.
      change (value 22 (Z.land (c mod 2^22 mod 2^22) (Z.ones 22))=value 22 (c mod 2^22)).
      rewrite Z.land_ones,!Z.mod_mod by lia. reflexivity. }
    rewrite (MatchFtqBus.same _ _ _ _ _ G),Z.mod_pow2_bits_low by lia. exact F.
  - intros [X [Y T]] M J.
    destruct (PhysicalPc.get d st H _ _ _ _ (width _ _ X)) as [P U].
    destruct (PhysicalPc.get d st H _ _ _ _ (width _ _ Y)) as [R V].
    set (x:=word st (id (root a))) in *. set (y:=word st (id (root b))) in *.
    assert (G:good d st 22 (op l) (Z.lor x y mod 2^22)).
    { split;[apply Z.mod_pos_bound;lia|]. apply (compute _ _ H _ _ _ _ _ _ T).
      unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in U,V. rewrite U,V.
      change (value 22 (Z.land (Z.lor (x mod 2^22 mod 2^22) (y mod 2^22 mod 2^22) mod 2^22 mod 2^22) (Z.ones 22))=
        value 22 (Z.lor x y mod 2^22)).
      now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ P),(Z.mod_small _ _ R) by lia. }
    rewrite (MatchFtqBus.same _ _ _ _ _ G),Z.mod_pow2_bits_low,Z.lor_spec by lia.
    apply orb_true_iff. apply orb_true_iff in M as [M|M];[left;exact (A X M J)|right;exact (D Y M J)].
Qed.

Variable q:link.
Hypothesis Q:atwidth q 43.
Definition majors := [3;15;19;23;35;51;55;99;103;111;115;47].
Hypothesis N:~In (code st q) majors.
Fixpoint guarded g := match g with
 | Loose _ => false | Off _ _ => true | Compare _ c=>existsb (Z.eqb c) majors
 | Gate _ a _ => guarded a end.
Lemma low g : control (row_at cells) q g -> guarded g=true -> B (id (pin g)) false.
Proof.
 induction g as [l|l r|l c|l a A r];cbn [control guarded pin].
 - discriminate.
 - intros [R D] _. exact (TrapLogic.band _ _ H _ _ _ _ _ false _ D eq_refl (tap_bit _ _ H _ _ _ R)).
 - intros [C D] M. apply existsb_exists in M as (u & U & E). apply Z.eqb_eq in E. subst u.
   assert (F:(code st q =? c)=false) by (apply Z.eqb_neq;intro Eq;apply N;now rewrite Eq).
   rewrite <-F.
   rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in C.
   assert (P:proper 7 (t q 43 11)) by (split;[exact Q|cbn [t offset size];lia]).
   destruct (good_tap d st H 7 _ ltac:(lia) P) as [V E].
   apply (compute _ _ H _ _ _ _ _ _ D). unfold ev,test,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold ev in E. rewrite E.
   change (value 1 (Z.land ((Z.b2z ((code st q mod 2^7) =? (c mod 2^7)) mod 2) mod 2) 1)
           = value 1 (Z.b2z (code st q =? c))).
   fold (code st q) in V. rewrite (Z.mod_small _ _ V), (Z.mod_small c (2^7) ltac:(lia)).
   destruct (code st q =? c);reflexivity.

 - intros (_ & T & R & D) M.
   destruct (good_tap d st H 1 r ltac:(lia) R) as [V E].
   destruct (bool1 _ V) as [b F]. rewrite F in E.
   exact (TrapLogic.band _ _ H _ _ _ _ _ false b D (A T M) E).
Qed.
Inductive block := One (g:gate) | Pad | Cat (a b:block).
Fixpoint sizeB v := match v with One _=>1|Pad=>7|Cat a b=>sizeB a+sizeB b end.
Fixpoint term v := match v with One g=>op (pin g)|Pad=>RV.lit 7 0
 | Cat a b=>join (sizeB a+sizeB b) (sizeB b) (term a) (term b) end.
Fixpoint ok f v := match v with
 | One g=>StqFastTypeCert.gate_b f q g && guarded g
 | Pad=>true | Cat a b=> (0 <? sizeB a) && (0 <? sizeB b) && (sizeB b <? 2^32) && ok f a && ok f b end.
Lemma zero ps v : ok (WbRobMask.cache ps) v=true -> good d st (sizeB v) (term v) 0.
Proof.
 induction v as [g| |a A b D];cbn [ok term sizeB].
 - rewrite andb_true_iff. intros [T M]. split;[cbn;lia|]. apply (low g);[|exact M].
   apply StqFastTypeCert.gate_ok in T. clear M. induction g;cbn [control] in *;
    unfold proper1,WbRobMask.shape,WbRobMask.eqn_at in *; rewrite !WbRobMask.cache_ok in T;tauto.
 - intros _. split;[cbn;lia|reflexivity].
 - rewrite !andb_true_iff,!Z.ltb_lt. intros [[[[X Y] Z] R] S].
   pose proof (LoadAddress.combine d st (sizeB a) (sizeB b) _ _ _ _ X (conj Y Z) (A R) (D S)) as J.
   unfold parts in J. rewrite !Zmod_0_l,Z.shiftl_0_l in J. exact J.
Qed.
End Circuit.
Definition bundle0 := ((L 133911 427 775), (L 133909 424 76), (Cat (One (Off (L 133907 403 457) (L 133899 400 97)))
 (Cat (Cat (Cat (Cat (Cat (One (Off (L 133888 403 456) (L 133880 400 96)))
 (One (Off (L 133847 400 95) (L 133838 394 70))))
 (Cat (One (Off (L 133833 400 94) (L 133832 394 69)))
 (One (Off (L 133813 403 451) (L 133803 400 93)))))
 (Cat (Cat (One (Off (L 133769 400 92) (L 133760 394 66)))
 (One (Off (L 133746 400 91) (L 133740 394 65))))
 (Cat (One (Off (L 133730 400 90) (L 133721 394 64)))
 Pad)))
 (Cat (Cat (Cat (One (Gate (L 133537 400 87) (Compare (L 133533 394 59) 47) (full (L 133536 394 60))))
 (One (Gate (L 133524 400 86) (Compare (L 133533 394 59) 47) (full (L 133523 394 58)))))
 (Cat (One (Gate (L 133513 419 150) (Gate (L 133133 403 427) (Compare (L 132832 394 16) 115) (full (L 133128 400 65))) (full (L 133512 417 261))))
 (One (Gate (L 133464 407 20) (Gate (L 133133 403 427) (Compare (L 132832 394 16) 115) (full (L 133128 400 65))) (full (L 133184 403 429))))))
 (Cat (Cat (One (Gate (L 133449 407 18) (Gate (L 133133 403 427) (Compare (L 132832 394 16) 115) (full (L 133128 400 65))) (full (L 133168 394 43))))
 (One (Gate (L 133447 407 17) (Gate (L 133133 403 427) (Compare (L 132832 394 16) 115) (full (L 133128 400 65))) (full (L 133154 394 42)))))
 (Cat (One (Gate (L 133431 407 16) (Gate (L 133133 403 427) (Compare (L 132832 394 16) 115) (full (L 133128 400 65))) (full (L 133144 394 41))))
 (One (Gate (L 133411 407 15) (Gate (L 133133 403 427) (Compare (L 132832 394 16) 115) (full (L 133128 400 65))) (full (L 133140 394 40))))))))
 (Cat (Cat (Cat (Cat (One (Gate (L 133393 407 14) (Gate (L 133133 403 427) (Compare (L 132832 394 16) 115) (full (L 133128 400 65))) (full (L 133135 394 39))))
 (One (Gate (L 133380 407 10) (Gate (L 133122 400 64) (Compare (L 132832 394 16) 115) (full (L 133111 394 38))) (full (L 133371 403 424)))))
 (Cat (One (Gate (L 133359 403 426) (Gate (L 133122 400 64) (Compare (L 132832 394 16) 115) (full (L 133111 394 38))) (full (L 133100 400 62))))
 (One (Gate (L 133350 400 85) (Compare (L 133335 394 56) 15) (full (L 133341 394 57))))))
 (Cat (Cat (One (Gate (L 133329 400 84) (Compare (L 133335 394 56) 15) (full (L 133327 394 55))))
 (One (Gate (L 133307 403 444) (Gate (L 133303 400 89) (Compare (L 133299 394 54) 51) (full (L 133582 394 63))) (t (L 125735 391 825) 43 25))))
 (Cat (One (Gate (L 133289 403 443) (Gate (L 133303 400 89) (Compare (L 133299 394 54) 51) (full (L 133582 394 63))) (full (L 133581 394 62))))
 (One (Gate (L 133253 400 88) (Compare (L 133299 394 54) 51) (full (L 133560 394 61)))))))
 (Cat (Cat (Cat (One (Compare (L 133230 394 53) 19))
 (One (Compare (L 133221 394 52) 35)))
 (Cat (One (Compare (L 133211 394 51) 3))
 (One (Compare (L 133205 394 50) 99))))
 (Cat (Cat (One (Compare (L 133196 394 49) 103))
 (One (Compare (L 133187 394 48) 111)))
 (Cat (One (Compare (L 133186 394 47) 23))
 (One (Compare (L 133185 394 46) 55))))))))).
Definition bundle1 := ((L 136410 427 778), (L 136409 424 81), (Cat (One (Off (L 136401 403 491) (L 136397 401 27)))
 (Cat (Cat (Cat (Cat (Cat (One (Off (L 136372 403 490) (L 136371 401 26)))
 (One (Off (L 136361 401 25) (L 136360 394 132))))
 (Cat (One (Off (L 136350 401 24) (L 136348 394 131)))
 (One (Off (L 136347 403 485) (L 136340 401 23)))))
 (Cat (Cat (One (Off (L 136328 401 22) (L 136321 394 128)))
 (One (Off (L 136305 401 21) (L 136296 394 127))))
 (Cat (One (Off (L 136280 401 20) (L 136273 394 126)))
 Pad)))
 (Cat (Cat (Cat (One (Gate (L 136031 401 17) (Compare (L 136029 394 121) 47) (full (L 136030 394 122))))
 (One (Gate (L 136026 401 16) (Compare (L 136029 394 121) 47) (full (L 136023 394 120)))))
 (Cat (One (Gate (L 136014 419 153) (Gate (L 135627 403 461) (Compare (L 135364 394 78) 115) (full (L 135626 400 105))) (full (L 136008 417 264))))
 (One (Gate (L 135978 407 44) (Gate (L 135627 403 461) (Compare (L 135364 394 78) 115) (full (L 135626 400 105))) (full (L 135675 403 463))))))
 (Cat (Cat (One (Gate (L 135976 407 42) (Gate (L 135627 403 461) (Compare (L 135364 394 78) 115) (full (L 135626 400 105))) (full (L 135650 394 105))))
 (One (Gate (L 135966 407 41) (Gate (L 135627 403 461) (Compare (L 135364 394 78) 115) (full (L 135626 400 105))) (full (L 135641 394 104)))))
 (Cat (One (Gate (L 135965 407 40) (Gate (L 135627 403 461) (Compare (L 135364 394 78) 115) (full (L 135626 400 105))) (full (L 135630 394 103))))
 (One (Gate (L 135954 407 39) (Gate (L 135627 403 461) (Compare (L 135364 394 78) 115) (full (L 135626 400 105))) (full (L 135629 394 102))))))))
 (Cat (Cat (Cat (Cat (One (Gate (L 135953 407 38) (Gate (L 135627 403 461) (Compare (L 135364 394 78) 115) (full (L 135626 400 105))) (full (L 135628 394 101))))
 (One (Gate (L 135942 407 34) (Gate (L 135622 400 104) (Compare (L 135364 394 78) 115) (full (L 135600 394 100))) (full (L 135932 403 458)))))
 (Cat (One (Gate (L 135918 403 460) (Gate (L 135622 400 104) (Compare (L 135364 394 78) 115) (full (L 135600 394 100))) (full (L 135588 400 102))))
 (One (Gate (L 135900 401 15) (Compare (L 135890 394 118) 15) (full (L 135892 394 119))))))
 (Cat (Cat (One (Gate (L 135884 401 14) (Compare (L 135890 394 118) 15) (full (L 135875 394 117))))
 (One (Gate (L 135847 403 478) (Gate (L 135837 401 19) (Compare (L 135823 394 116) 51) (full (L 136103 394 125))) (t (L 126009 391 826) 43 25))))
 (Cat (One (Gate (L 135811 403 477) (Gate (L 135837 401 19) (Compare (L 135823 394 116) 51) (full (L 136103 394 125))) (full (L 136072 394 124))))
 (One (Gate (L 135777 401 18) (Compare (L 135823 394 116) 51) (full (L 136043 394 123)))))))
 (Cat (Cat (Cat (One (Compare (L 135761 394 115) 19))
 (One (Compare (L 135752 394 114) 35)))
 (Cat (One (Compare (L 135749 394 113) 3))
 (One (Compare (L 135738 394 112) 99))))
 (Cat (Cat (One (Compare (L 135728 394 111) 103))
 (One (Compare (L 135716 394 110) 111)))
 (Cat (One (Compare (L 135701 394 109) 23))
 (One (Compare (L 135683 394 108) 55))))))))).
Definition bundle2 := ((L 138897 427 781), (L 138895 424 86), (Cat (One (Off (L 138884 403 525) (L 138881 401 67)))
 (Cat (Cat (Cat (Cat (Cat (One (Off (L 138865 403 524) (L 138859 401 66)))
 (One (Off (L 138856 401 65) (L 138855 394 194))))
 (Cat (One (Off (L 138852 401 64) (L 138851 394 193)))
 (One (Off (L 138843 403 519) (L 138839 401 63)))))
 (Cat (Cat (One (Off (L 138813 401 62) (L 138812 394 190)))
 (One (Off (L 138808 401 61) (L 138804 394 189))))
 (Cat (One (Off (L 138802 401 60) (L 138799 394 188)))
 Pad)))
 (Cat (Cat (Cat (One (Gate (L 138527 401 57) (Compare (L 138519 394 183) 47) (full (L 138522 394 184))))
 (One (Gate (L 138510 401 56) (Compare (L 138519 394 183) 47) (full (L 138507 394 182)))))
 (Cat (One (Gate (L 138495 419 156) (Gate (L 138117 403 495) (Compare (L 137906 394 140) 115) (full (L 138114 401 35))) (full (L 138487 417 267))))
 (One (Gate (L 138471 407 68) (Gate (L 138117 403 495) (Compare (L 137906 394 140) 115) (full (L 138114 401 35))) (full (L 138205 403 497))))))
 (Cat (Cat (One (Gate (L 138469 407 66) (Gate (L 138117 403 495) (Compare (L 137906 394 140) 115) (full (L 138114 401 35))) (full (L 138181 394 167))))
 (One (Gate (L 138466 407 65) (Gate (L 138117 403 495) (Compare (L 137906 394 140) 115) (full (L 138114 401 35))) (full (L 138170 394 166)))))
 (Cat (One (Gate (L 138459 407 64) (Gate (L 138117 403 495) (Compare (L 137906 394 140) 115) (full (L 138114 401 35))) (full (L 138159 394 165))))
 (One (Gate (L 138454 407 63) (Gate (L 138117 403 495) (Compare (L 137906 394 140) 115) (full (L 138114 401 35))) (full (L 138145 394 164))))))))
 (Cat (Cat (Cat (Cat (One (Gate (L 138441 407 62) (Gate (L 138117 403 495) (Compare (L 137906 394 140) 115) (full (L 138114 401 35))) (full (L 138127 394 163))))
 (One (Gate (L 138429 407 58) (Gate (L 138105 401 34) (Compare (L 137906 394 140) 115) (full (L 138085 394 162))) (full (L 138428 403 492)))))
 (Cat (One (Gate (L 138423 403 494) (Gate (L 138105 401 34) (Compare (L 137906 394 140) 115) (full (L 138085 394 162))) (full (L 138074 401 32))))
 (One (Gate (L 138419 401 55) (Compare (L 138413 394 180) 15) (full (L 138418 394 181))))))
 (Cat (Cat (One (Gate (L 138406 401 54) (Compare (L 138413 394 180) 15) (full (L 138405 394 179))))
 (One (Gate (L 138395 403 512) (Gate (L 138394 401 59) (Compare (L 138384 394 178) 51) (full (L 138621 394 187))) (t (L 126313 391 827) 43 25))))
 (Cat (One (Gate (L 138369 403 511) (Gate (L 138394 401 59) (Compare (L 138384 394 178) 51) (full (L 138621 394 187))) (full (L 138600 394 186))))
 (One (Gate (L 138335 401 58) (Compare (L 138384 394 178) 51) (full (L 138577 394 185)))))))
 (Cat (Cat (Cat (One (Compare (L 138304 394 177) 19))
 (One (Compare (L 138285 394 176) 35)))
 (Cat (One (Compare (L 138271 394 175) 3))
 (One (Compare (L 138258 394 174) 99))))
 (Cat (Cat (One (Compare (L 138245 394 173) 103))
 (One (Compare (L 138234 394 172) 111)))
 (Cat (One (Compare (L 138221 394 171) 23))
 (One (Compare (L 138217 394 170) 55))))))))).
Definition bundle3 := ((L 141428 427 784), (L 141424 424 91), (Cat (One (Off (L 141420 403 559) (L 141412 401 107)))
 (Cat (Cat (Cat (Cat (Cat (One (Off (L 141393 403 558) (L 141386 401 106)))
 (One (Off (L 141351 401 105) (L 141347 394 256))))
 (Cat (One (Off (L 141338 401 104) (L 141334 394 255)))
 (One (Off (L 141324 403 553) (L 141322 401 103)))))
 (Cat (Cat (One (Off (L 141305 401 102) (L 141297 394 252)))
 (One (Off (L 141296 401 101) (L 141295 394 251))))
 (Cat (One (Off (L 141294 401 100) (L 141293 394 250)))
 Pad)))
 (Cat (Cat (Cat (One (Gate (L 141062 401 97) (Compare (L 141048 394 245) 47) (full (L 141057 394 246))))
 (One (Gate (L 141038 401 96) (Compare (L 141048 394 245) 47) (full (L 141037 394 244)))))
 (Cat (One (Gate (L 141025 419 159) (Gate (L 140651 403 529) (Compare (L 140445 394 202) 115) (full (L 140643 401 75))) (full (L 141023 417 270))))
 (One (Gate (L 140968 407 92) (Gate (L 140651 403 529) (Compare (L 140445 394 202) 115) (full (L 140643 401 75))) (full (L 140749 403 531))))))
 (Cat (Cat (One (Gate (L 140959 407 90) (Gate (L 140651 403 529) (Compare (L 140445 394 202) 115) (full (L 140643 401 75))) (full (L 140702 394 229))))
 (One (Gate (L 140950 407 89) (Gate (L 140651 403 529) (Compare (L 140445 394 202) 115) (full (L 140643 401 75))) (full (L 140689 394 228)))))
 (Cat (One (Gate (L 140943 407 88) (Gate (L 140651 403 529) (Compare (L 140445 394 202) 115) (full (L 140643 401 75))) (full (L 140678 394 227))))
 (One (Gate (L 140936 407 87) (Gate (L 140651 403 529) (Compare (L 140445 394 202) 115) (full (L 140643 401 75))) (full (L 140666 394 226))))))))
 (Cat (Cat (Cat (Cat (One (Gate (L 140927 407 86) (Gate (L 140651 403 529) (Compare (L 140445 394 202) 115) (full (L 140643 401 75))) (full (L 140662 394 225))))
 (One (Gate (L 140916 407 82) (Gate (L 140637 401 74) (Compare (L 140445 394 202) 115) (full (L 140617 394 224))) (full (L 140915 403 526)))))
 (Cat (One (Gate (L 140914 403 528) (Gate (L 140637 401 74) (Compare (L 140445 394 202) 115) (full (L 140617 394 224))) (full (L 140606 401 72))))
 (One (Gate (L 140913 401 95) (Compare (L 140911 394 242) 15) (full (L 140912 394 243))))))
 (Cat (Cat (One (Gate (L 140907 401 94) (Compare (L 140911 394 242) 15) (full (L 140901 394 241))))
 (One (Gate (L 140892 403 546) (Gate (L 140885 401 99) (Compare (L 140872 394 240) 51) (full (L 141175 394 249))) (t (L 126581 391 828) 43 25))))
 (Cat (One (Gate (L 140869 403 545) (Gate (L 140885 401 99) (Compare (L 140872 394 240) 51) (full (L 141175 394 249))) (full (L 141142 394 248))))
 (One (Gate (L 140853 401 98) (Compare (L 140872 394 240) 51) (full (L 141091 394 247)))))))
 (Cat (Cat (Cat (One (Compare (L 140844 394 239) 19))
 (One (Compare (L 140842 394 238) 35)))
 (Cat (One (Compare (L 140833 394 237) 3))
 (One (Compare (L 140818 394 236) 99))))
 (Cat (Cat (One (Compare (L 140800 394 235) 103))
 (One (Compare (L 140785 394 234) 111)))
 (Cat (One (Compare (L 140780 394 233) 23))
 (One (Compare (L 140770 394 232) 55))))))))).
Definition bundle4 := ((L 143967 427 787), (L 143957 424 96), (Cat (One (Off (L 143943 404 23) (L 143934 401 147)))
 (Cat (Cat (Cat (Cat (Cat (One (Off (L 143914 404 22) (L 143905 401 146)))
 (One (Off (L 143889 401 145) (L 143883 394 318))))
 (Cat (One (Off (L 143870 401 144) (L 143865 394 317)))
 (One (Off (L 143861 404 17) (L 143854 401 143)))))
 (Cat (Cat (One (Off (L 143834 401 142) (L 143827 394 314)))
 (One (Off (L 143812 401 141) (L 143802 394 313))))
 (Cat (One (Off (L 143787 401 140) (L 143784 394 312)))
 Pad)))
 (Cat (Cat (Cat (One (Gate (L 143614 401 137) (Compare (L 143593 394 307) 47) (full (L 143603 394 308))))
 (One (Gate (L 143575 401 136) (Compare (L 143593 394 307) 47) (full (L 143565 394 306)))))
 (Cat (One (Gate (L 143547 419 162) (Gate (L 143194 403 563) (Compare (L 142942 394 264) 115) (full (L 143184 401 115))) (full (L 143539 417 273))))
 (One (Gate (L 143504 407 116) (Gate (L 143194 403 563) (Compare (L 142942 394 264) 115) (full (L 143184 401 115))) (full (L 143287 403 565))))))
 (Cat (Cat (One (Gate (L 143492 407 114) (Gate (L 143194 403 563) (Compare (L 142942 394 264) 115) (full (L 143184 401 115))) (full (L 143260 394 291))))
 (One (Gate (L 143480 407 113) (Gate (L 143194 403 563) (Compare (L 142942 394 264) 115) (full (L 143184 401 115))) (full (L 143244 394 290)))))
 (Cat (One (Gate (L 143477 407 112) (Gate (L 143194 403 563) (Compare (L 142942 394 264) 115) (full (L 143184 401 115))) (full (L 143228 394 289))))
 (One (Gate (L 143468 407 111) (Gate (L 143194 403 563) (Compare (L 142942 394 264) 115) (full (L 143184 401 115))) (full (L 143222 394 288))))))))
 (Cat (Cat (Cat (Cat (One (Gate (L 143457 407 110) (Gate (L 143194 403 563) (Compare (L 142942 394 264) 115) (full (L 143184 401 115))) (full (L 143214 394 287))))
 (One (Gate (L 143446 407 106) (Gate (L 143165 401 114) (Compare (L 142942 394 264) 115) (full (L 143133 394 286))) (full (L 143438 403 560)))))
 (Cat (One (Gate (L 143422 403 562) (Gate (L 143165 401 114) (Compare (L 142942 394 264) 115) (full (L 143133 394 286))) (full (L 143123 401 112))))
 (One (Gate (L 143405 401 135) (Compare (L 143399 394 304) 15) (full (L 143403 394 305))))))
 (Cat (Cat (One (Gate (L 143390 401 134) (Compare (L 143399 394 304) 15) (full (L 143386 394 303))))
 (One (Gate (L 143374 404 10) (Gate (L 143369 401 139) (Compare (L 143360 394 302) 51) (full (L 143700 394 311))) (t (L 126870 391 829) 43 25))))
 (Cat (One (Gate (L 143357 404 9) (Gate (L 143369 401 139) (Compare (L 143360 394 302) 51) (full (L 143700 394 311))) (full (L 143683 394 310))))
 (One (Gate (L 143354 401 138) (Compare (L 143360 394 302) 51) (full (L 143650 394 309)))))))
 (Cat (Cat (Cat (One (Compare (L 143342 394 301) 19))
 (One (Compare (L 143332 394 300) 35)))
 (Cat (One (Compare (L 143318 394 299) 3))
 (One (Compare (L 143316 394 298) 99))))
 (Cat (Cat (One (Compare (L 143309 394 297) 103))
 (One (Compare (L 143307 394 296) 111)))
 (Cat (One (Compare (L 143297 394 295) 23))
 (One (Compare (L 143295 394 294) 55))))))))).
Definition bundle5 := ((L 146515 427 790), (L 146514 424 101), (Cat (One (Off (L 146504 404 57) (L 146495 401 187)))
 (Cat (Cat (Cat (Cat (Cat (One (Off (L 146462 404 56) (L 146454 401 186)))
 (One (Off (L 146437 401 185) (L 146427 394 380))))
 (Cat (One (Off (L 146408 401 184) (L 146398 394 379)))
 (One (Off (L 146384 404 51) (L 146375 401 183)))))
 (Cat (Cat (One (Off (L 146353 401 182) (L 146344 394 376)))
 (One (Off (L 146332 401 181) (L 146329 394 375))))
 (Cat (One (Off (L 146324 401 180) (L 146315 394 374)))
 Pad)))
 (Cat (Cat (Cat (One (Gate (L 146141 401 177) (Compare (L 146131 394 369) 47) (full (L 146139 394 370))))
 (One (Gate (L 146129 401 176) (Compare (L 146131 394 369) 47) (full (L 146128 394 368)))))
 (Cat (One (Gate (L 146106 419 165) (Gate (L 145731 404 27) (Compare (L 145427 394 326) 115) (full (L 145726 401 155))) (full (L 146097 417 276))))
 (One (Gate (L 146055 407 140) (Gate (L 145731 404 27) (Compare (L 145427 394 326) 115) (full (L 145726 401 155))) (full (L 145784 404 29))))))
 (Cat (Cat (One (Gate (L 146035 407 138) (Gate (L 145731 404 27) (Compare (L 145427 394 326) 115) (full (L 145726 401 155))) (full (L 145758 394 353))))
 (One (Gate (L 146016 407 137) (Gate (L 145731 404 27) (Compare (L 145427 394 326) 115) (full (L 145726 401 155))) (full (L 145751 394 352)))))
 (Cat (One (Gate (L 146002 407 136) (Gate (L 145731 404 27) (Compare (L 145427 394 326) 115) (full (L 145726 401 155))) (full (L 145749 394 351))))
 (One (Gate (L 145987 407 135) (Gate (L 145731 404 27) (Compare (L 145427 394 326) 115) (full (L 145726 401 155))) (full (L 145740 394 350))))))))
 (Cat (Cat (Cat (Cat (One (Gate (L 145974 407 134) (Gate (L 145731 404 27) (Compare (L 145427 394 326) 115) (full (L 145726 401 155))) (full (L 145737 394 349))))
 (One (Gate (L 145964 407 130) (Gate (L 145725 401 154) (Compare (L 145427 394 326) 115) (full (L 145689 394 348))) (full (L 145955 404 24)))))
 (Cat (One (Gate (L 145947 404 26) (Gate (L 145725 401 154) (Compare (L 145427 394 326) 115) (full (L 145689 394 348))) (full (L 145672 401 152))))
 (One (Gate (L 145945 401 175) (Compare (L 145927 394 366) 15) (full (L 145935 394 367))))))
 (Cat (Cat (One (Gate (L 145921 401 174) (Compare (L 145927 394 366) 15) (full (L 145919 394 365))))
 (One (Gate (L 145907 404 44) (Gate (L 145901 401 179) (Compare (L 145889 394 364) 51) (full (L 146195 394 373))) (t (L 127168 391 830) 43 25))))
 (Cat (One (Gate (L 145875 404 43) (Gate (L 145901 401 179) (Compare (L 145889 394 364) 51) (full (L 146195 394 373))) (full (L 146182 394 372))))
 (One (Gate (L 145837 401 178) (Compare (L 145889 394 364) 51) (full (L 146156 394 371)))))))
 (Cat (Cat (Cat (One (Compare (L 145824 394 363) 19))
 (One (Compare (L 145815 394 362) 35)))
 (Cat (One (Compare (L 145807 394 361) 3))
 (One (Compare (L 145802 394 360) 99))))
 (Cat (Cat (One (Compare (L 145801 394 359) 103))
 (One (Compare (L 145800 394 358) 111)))
 (Cat (One (Compare (L 145797 394 357) 23))
 (One (Compare (L 145792 394 356) 55))))))))).
Definition bundle6 := ((L 149011 427 793), (L 149004 424 106), (Cat (One (Off (L 148991 404 91) (L 148990 401 227)))
 (Cat (Cat (Cat (Cat (Cat (One (Off (L 148979 404 90) (L 148978 401 226)))
 (One (Off (L 148965 401 225) (L 148963 394 442))))
 (Cat (One (Off (L 148954 401 224) (L 148952 394 441)))
 (One (Off (L 148943 404 85) (L 148935 401 223)))))
 (Cat (Cat (One (Off (L 148902 401 222) (L 148894 394 438)))
 (One (Off (L 148888 401 221) (L 148886 394 437))))
 (Cat (One (Off (L 148867 401 220) (L 148857 394 436)))
 Pad)))
 (Cat (Cat (Cat (One (Gate (L 148639 401 217) (Compare (L 148631 394 431) 47) (full (L 148635 394 432))))
 (One (Gate (L 148622 401 216) (Compare (L 148631 394 431) 47) (full (L 148612 394 430)))))
 (Cat (One (Gate (L 148606 419 168) (Gate (L 148229 404 61) (Compare (L 147958 394 388) 115) (full (L 148228 401 195))) (full (L 148602 417 279))))
 (One (Gate (L 148581 407 164) (Gate (L 148229 404 61) (Compare (L 147958 394 388) 115) (full (L 148228 401 195))) (full (L 148269 404 63))))))
 (Cat (Cat (One (Gate (L 148574 407 162) (Gate (L 148229 404 61) (Compare (L 147958 394 388) 115) (full (L 148228 401 195))) (full (L 148246 394 415))))
 (One (Gate (L 148570 407 161) (Gate (L 148229 404 61) (Compare (L 147958 394 388) 115) (full (L 148228 401 195))) (full (L 148245 394 414)))))
 (Cat (One (Gate (L 148563 407 160) (Gate (L 148229 404 61) (Compare (L 147958 394 388) 115) (full (L 148228 401 195))) (full (L 148244 394 413))))
 (One (Gate (L 148546 407 159) (Gate (L 148229 404 61) (Compare (L 147958 394 388) 115) (full (L 148228 401 195))) (full (L 148241 394 412))))))))
 (Cat (Cat (Cat (Cat (One (Gate (L 148531 407 158) (Gate (L 148229 404 61) (Compare (L 147958 394 388) 115) (full (L 148228 401 195))) (full (L 148238 394 411))))
 (One (Gate (L 148515 407 154) (Gate (L 148213 401 194) (Compare (L 147958 394 388) 115) (full (L 148197 394 410))) (full (L 148508 404 58)))))
 (Cat (One (Gate (L 148507 404 60) (Gate (L 148213 401 194) (Compare (L 147958 394 388) 115) (full (L 148197 394 410))) (full (L 148194 401 192))))
 (One (Gate (L 148490 401 215) (Compare (L 148470 394 428) 15) (full (L 148480 394 429))))))
 (Cat (Cat (One (Gate (L 148451 401 214) (Compare (L 148470 394 428) 15) (full (L 148447 394 427))))
 (One (Gate (L 148425 404 78) (Gate (L 148418 401 219) (Compare (L 148409 394 426) 51) (full (L 148684 394 435))) (t (L 127430 391 831) 43 25))))
 (Cat (One (Gate (L 148395 404 77) (Gate (L 148418 401 219) (Compare (L 148409 394 426) 51) (full (L 148684 394 435))) (full (L 148665 394 434))))
 (One (Gate (L 148370 401 218) (Compare (L 148409 394 426) 51) (full (L 148646 394 433)))))))
 (Cat (Cat (Cat (One (Compare (L 148356 394 425) 19))
 (One (Compare (L 148350 394 424) 35)))
 (Cat (One (Compare (L 148338 394 423) 3))
 (One (Compare (L 148323 394 422) 99))))
 (Cat (Cat (One (Compare (L 148305 394 421) 103))
 (One (Compare (L 148293 394 420) 111)))
 (Cat (One (Compare (L 148284 394 419) 23))
 (One (Compare (L 148278 394 418) 55))))))))).
Definition bundle7 := ((L 151494 427 796), (L 151489 424 111), (Cat (One (Off (L 151480 404 125) (L 151477 401 267)))
 (Cat (Cat (Cat (Cat (Cat (One (Off (L 151474 404 124) (L 151473 401 266)))
 (One (Off (L 151462 401 265) (L 151458 394 504))))
 (Cat (One (Off (L 151453 401 264) (L 151445 394 503)))
 (One (Off (L 151431 404 119) (L 151430 401 263)))))
 (Cat (Cat (One (Off (L 151419 401 262) (L 151418 394 500)))
 (One (Off (L 151408 401 261) (L 151406 394 499))))
 (Cat (One (Off (L 151404 401 260) (L 151397 394 498)))
 Pad)))
 (Cat (Cat (Cat (One (Gate (L 151123 401 257) (Compare (L 151113 394 493) 47) (full (L 151116 394 494))))
 (One (Gate (L 151104 401 256) (Compare (L 151113 394 493) 47) (full (L 151101 394 492)))))
 (Cat (One (Gate (L 151091 419 171) (Gate (L 150712 404 95) (Compare (L 150478 394 450) 115) (full (L 150708 401 235))) (full (L 151090 417 282))))
 (One (Gate (L 151080 407 188) (Gate (L 150712 404 95) (Compare (L 150478 394 450) 115) (full (L 150708 401 235))) (full (L 150800 404 97))))))
 (Cat (Cat (One (Gate (L 151070 407 186) (Gate (L 150712 404 95) (Compare (L 150478 394 450) 115) (full (L 150708 401 235))) (full (L 150767 394 477))))
 (One (Gate (L 151063 407 185) (Gate (L 150712 404 95) (Compare (L 150478 394 450) 115) (full (L 150708 401 235))) (full (L 150750 394 476)))))
 (Cat (One (Gate (L 151046 407 184) (Gate (L 150712 404 95) (Compare (L 150478 394 450) 115) (full (L 150708 401 235))) (full (L 150736 394 475))))
 (One (Gate (L 151045 407 183) (Gate (L 150712 404 95) (Compare (L 150478 394 450) 115) (full (L 150708 401 235))) (full (L 150729 394 474))))))))
 (Cat (Cat (Cat (Cat (One (Gate (L 151038 407 182) (Gate (L 150712 404 95) (Compare (L 150478 394 450) 115) (full (L 150708 401 235))) (full (L 150722 394 473))))
 (One (Gate (L 151036 407 178) (Gate (L 150699 401 234) (Compare (L 150478 394 450) 115) (full (L 150688 394 472))) (full (L 151034 404 92)))))
 (Cat (One (Gate (L 151024 404 94) (Gate (L 150699 401 234) (Compare (L 150478 394 450) 115) (full (L 150688 394 472))) (full (L 150686 401 232))))
 (One (Gate (L 151023 401 255) (Compare (L 151012 394 490) 15) (full (L 151018 394 491))))))
 (Cat (Cat (One (Gate (L 151011 401 254) (Compare (L 151012 394 490) 15) (full (L 151006 394 489))))
 (One (Gate (L 150983 404 112) (Gate (L 150975 401 259) (Compare (L 150957 394 488) 51) (full (L 151212 394 497))) (t (L 127744 391 832) 43 25))))
 (Cat (One (Gate (L 150950 404 111) (Gate (L 150975 401 259) (Compare (L 150957 394 488) 51) (full (L 151212 394 497))) (full (L 151196 394 496))))
 (One (Gate (L 150907 401 258) (Compare (L 150957 394 488) 51) (full (L 151157 394 495)))))))
 (Cat (Cat (Cat (One (Compare (L 150877 394 487) 19))
 (One (Compare (L 150864 394 486) 35)))
 (Cat (One (Compare (L 150856 394 485) 3))
 (One (Compare (L 150841 394 484) 99))))
 (Cat (Cat (One (Compare (L 150835 394 483) 103))
 (One (Compare (L 150827 394 482) 111)))
 (Cat (One (Compare (L 150815 394 481) 23))
 (One (Compare (L 150810 394 480) 55))))))))).
Definition bundle i := nth i [bundle0;bundle1;bundle2;bundle3;bundle4;bundle5;bundle6;bundle7] bundle0.
Definition hi i:=fst (fst (bundle i)).
Definition red i:=snd (fst (bundle i)).
Definition pack i:=snd (bundle i).
Definition check f i:=ok (queue (StqFastTypePins.port i)) f (pack i).
Lemma cert:forallb (check (WbRobMask.cache StqFastTypePins.ps)) (seq 0 8)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma layout i:(i<8)%nat ->
 member (bits (StqFastTypePins.port i)) (id (hi i))=true /\
 WbRobMask.eqn_at (row_at cells) (red i) 1 (VExprUniOp VUniOr (term (pack i))) /\
 WbRobMask.eqn_at (row_at cells) (hi i) 1 (VExprUniOp VUniNot (op (red i))).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor|]);lia. Qed.
End PipelineMajorPins.
