From Coq Require Import btauto.Btauto.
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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutPtwNextHit HumaDutMatchFtqLogic HumaDutCapture HumaDutPrfEdge HumaDutCsrIrq.
From Huma Require Import HumaDutStqWrite HumaDutWalkNextBarePhase HumaDutPtwNextDrobStep.
Import StqWrite ArbBus.
From Huma Require Import HumaDutPipelineLoadHeldMmLlcHeld HumaDutPtwNextLineResponse.
Module PipelineLoadHeldMmLlcDispatch.
Definition coherent u:=cut u 621 2=3 -> cut u 577 4=0.
Lemma read code u: (8<=code<=11) -> (code=11 -> cut u 1 4=0) ->
 coherent (parts code (parts u 0 45 576) 4 621).
Proof.
 intros I V. unfold coherent. repeat rewrite cut_split by lia.
 change (cut code 0 2=3 -> cut (parts code (parts u 0 45 576) 4 621) 577 4=0). rewrite !cut_split by lia. change (cut code 0 2=3 -> cut u 1 4=0).
 intro K. apply V. rewrite cut_zero in K by lia. assert (code=8 \/ code=9 \/ code=10 \/ code=11) as [->|[->|[->| ->]]] by lia;try discriminate;reflexivity.
Qed.
Lemma fixed code u: (code=12 \/ code=13) -> coherent (parts code u 4 621).
Proof.
 unfold coherent. rewrite cut_split by lia. intros [->| ->];discriminate.
Qed.
Section Run.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Lemma choose k p n w c t f b v q:
 row_at cells p n=Some (assignment k w (VExprCond c t f)) ->
 0<w -> ev d st c=value 1 (Z.b2z b) -> good d st w t v -> good d st w f q ->
 word st k=if b then v else q.
Proof.
 intros T W A [X B] [Y C]. apply (MatchFtqBus.same d st k w).
 split;[destruct b;assumption|]. apply (compute _ _ H _ _ _ _ _ _ T).
 apply Pack.resize_same;[exact W|destruct b;assumption|].
 unfold ev. cbn [evalExpr]. fold (ev d st). rewrite A,B,C. destruct b;reflexivity.
Qed.
Lemma before:(word st 268507=3 -> word st 268505=0) -> coherent (word st 277042).
Proof.
 intro Q.
 pose proof (PtwLineResponse.joined d st 1 621 (node 194558) _ _ _ ltac:(lia) ltac:(lia)
  (PhysicalPc.get _ _ H 194558 1 456 33 ltac:(vm_compute;auto))
  (good_tap _ _ H 621 (Tap 194571 622 (Some 0) 466 661) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))) as B.
 pose proof (PtwLineResponse.joined d st 3 622 (RV.lit 3 6) _ 6 _ ltac:(lia) ltac:(lia)
  ltac:(split;[lia|reflexivity]) B) as D.
 rewrite (choose 277042 470 676 625 (node 194556) (join 625 622 (RV.lit 3 6) (join 622 621 (node 194558) (tap_expr 621 (Tap 194571 622 (Some 0) 466 661)))) (node 194537) _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia)
  (tap_bit _ _ H 194556 466 663 ltac:(vm_compute;auto)) D (PhysicalPc.get _ _ H 194537 625 448 210 ltac:(vm_compute;auto))).
 destruct (flag st 194556);[|exact (PipelineLoadHeldMmLlcHeld.pop _ _ H Q)].
 unfold coherent. intro X. pose proof (f_equal (fun u=>cut u 1 1) X) as M.
 cbv beta in M. rewrite WalkPhase.nested,cut_split in M by lia. discriminate.
Qed.
Lemma pass k p n i u xp xn j :
 row_at cells p n=Some (assignment k 625 (VExprCond (node 194603) (node i) (node u))) ->
 input_at u 1 j -> located xp xn i 625 -> flag st 194603=true ->
 coherent (word st i) -> coherent (word st k).
Proof.
 intros T I A F K.
 destruct (PhysicalPc.get _ _ H _ _ _ _ A) as [W V].
 pose proof (tap_bit _ _ H 194603 485 188 ltac:(vm_compute;auto)) as C. rewrite F in C.
 rewrite (MatchFtqBus.same d st k 625 (word st i)).
 - exact K.
 - split;[exact W|]. exact (mux_value _ _ H _ _ _ _ _ _ _ _ T ltac:(lia) W C V (U _ _ _ I)).
Qed.
Lemma send: coherent (word st 277042) -> cut (word st 277041) 1 4=0 ->
 coherent (word st 276970).
Proof.
 intros I C.
 rewrite (choose 276970 517 321 625 (node 194603) (node 276936) (node 277042) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 194603 485 188 ltac:(vm_compute;auto))
  (PhysicalPc.get _ _ H 276936 625 513 213 ltac:(vm_compute;auto))
  (PhysicalPc.get _ _ H 277042 625 470 676 ltac:(vm_compute;auto))).
 destruct (flag st 194603) eqn:F;[|exact I].
 apply (pass 276936 513 213 276935 366500 511 140 1896 ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) F).
 { pose proof (good_tap _ _ H 621 (Tap 277040 1244 (Some 0) 477 107) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as R.
   pose proof (PtwLineResponse.joined d st 4 621 (RV.lit 4 13) _ 13 _ ltac:(lia) ltac:(lia)
     ltac:(split;[lia|reflexivity]) R) as D.
   rewrite (choose 276935 511 140 625 (tap_expr 1 (Tap 194599 6 (Some 5) 487 88)) (join 625 621 (RV.lit 4 13) (VExprPriSelectConstRange (node 277040) (RV.num 620) (RV.num 0))) (node 276942) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (RobFlags.bit_at _ _ H (Tap 194599 6 (Some 5) 487 88) ltac:(vm_compute;repeat constructor;discriminate))
    D (PhysicalPc.get _ _ H 276942 625 509 101 ltac:(vm_compute;auto))).
   destruct (pick st 1 (Tap 194599 6 (Some 5) 487 88)=?1);[apply fixed;auto|]. clear R D.
 apply (pass 276942 509 101 276941 366503 507 113 1899 ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) F).
 { pose proof (good_tap _ _ H 621 (Tap 277040 1244 (Some 622) 477 107) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as R.
   pose proof (PtwLineResponse.joined d st 4 621 (RV.lit 4 12) _ 12 _ ltac:(lia) ltac:(lia)
     ltac:(split;[lia|reflexivity]) R) as D.
   rewrite (choose 276941 507 113 625 (tap_expr 1 (Tap 194599 6 (Some 4) 487 88)) (join 625 621 (RV.lit 4 12) (VExprPriSelectConstRange (node 277040) (RV.num 1242) (RV.num 622))) (node 276948) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (RobFlags.bit_at _ _ H (Tap 194599 6 (Some 4) 487 88) ltac:(vm_compute;repeat constructor;discriminate))
    D (PhysicalPc.get _ _ H 276948 625 504 847 ltac:(vm_compute;auto))).
   destruct (pick st 1 (Tap 194599 6 (Some 4) 487 88)=?1);[apply fixed;auto|]. clear R D.
 apply (pass 276948 504 847 276947 366506 504 450 1902 ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) F).
 { pose proof (good_tap _ _ H 45 (Tap 277041 184 (Some 0) 470 675) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as R.
   pose proof (PtwLineResponse.joined d st 45 576 _ (RV.lit 576 0) _ 0 ltac:(lia) ltac:(lia) R
      ltac:(split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity])) as T.
   pose proof (PtwLineResponse.joined d st 4 621 (RV.lit 4 11) _ 11 _ ltac:(lia) ltac:(lia)
     ltac:(split;[lia|reflexivity]) T) as D.
   rewrite (choose 276947 504 450 625 (tap_expr 1 (Tap 194599 6 (Some 3) 487 88)) (join 625 621 (RV.lit 4 11) (join 621 576 (VExprPriSelectConstRange (node 277041) (RV.num 44) (RV.num 0)) (RV.lit 576 0))) (node 276954) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (RobFlags.bit_at _ _ H (Tap 194599 6 (Some 3) 487 88) ltac:(vm_compute;repeat constructor;discriminate))
    D (PhysicalPc.get _ _ H 276954 625 503 705 ltac:(vm_compute;auto))).
   destruct (pick st 1 (Tap 194599 6 (Some 3) 487 88)=?1);[apply read;[lia|intro;change (cut (cut (word st 277041) 0 45) 1 4=0);rewrite WalkPhase.nested by lia;exact C]|]. clear R T D.
 apply (pass 276954 503 705 276953 366509 502 813 1905 ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) F).
 { pose proof (good_tap _ _ H 45 (Tap 277041 184 (Some 46) 470 675) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as R.
   pose proof (PtwLineResponse.joined d st 45 576 _ (RV.lit 576 0) _ 0 ltac:(lia) ltac:(lia) R
      ltac:(split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity])) as T.
   pose proof (PtwLineResponse.joined d st 4 621 (RV.lit 4 10) _ 10 _ ltac:(lia) ltac:(lia)
     ltac:(split;[lia|reflexivity]) T) as D.
   rewrite (choose 276953 502 813 625 (tap_expr 1 (Tap 194599 6 (Some 2) 487 88)) (join 625 621 (RV.lit 4 10) (join 621 576 (VExprPriSelectConstRange (node 277041) (RV.num 90) (RV.num 46)) (RV.lit 576 0))) (node 276960) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (RobFlags.bit_at _ _ H (Tap 194599 6 (Some 2) 487 88) ltac:(vm_compute;repeat constructor;discriminate))
    D (PhysicalPc.get _ _ H 276960 625 502 221 ltac:(vm_compute;auto))).
   destruct (pick st 1 (Tap 194599 6 (Some 2) 487 88)=?1);[apply read;lia|]. clear R T D.
 apply (pass 276960 502 221 276959 366512 501 529 1908 ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) F).
 { pose proof (good_tap _ _ H 45 (Tap 277041 184 (Some 92) 470 675) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as R.
   pose proof (PtwLineResponse.joined d st 45 576 _ (RV.lit 576 0) _ 0 ltac:(lia) ltac:(lia) R
      ltac:(split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity])) as T.
   pose proof (PtwLineResponse.joined d st 4 621 (RV.lit 4 9) _ 9 _ ltac:(lia) ltac:(lia)
     ltac:(split;[lia|reflexivity]) T) as D.
   rewrite (choose 276959 501 529 625 (tap_expr 1 (Tap 194599 6 (Some 1) 487 88)) (join 625 621 (RV.lit 4 9) (join 621 576 (VExprPriSelectConstRange (node 277041) (RV.num 136) (RV.num 92)) (RV.lit 576 0))) (node 276966) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (RobFlags.bit_at _ _ H (Tap 194599 6 (Some 1) 487 88) ltac:(vm_compute;repeat constructor;discriminate))
    D (PhysicalPc.get _ _ H 276966 625 501 106 ltac:(vm_compute;auto))).
   destruct (pick st 1 (Tap 194599 6 (Some 1) 487 88)=?1);[apply read;lia|]. clear R T D.
 apply (pass 276966 501 106 276965 366515 492 368 1911 ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) F).
 { pose proof (good_tap _ _ H 45 (Tap 277041 184 (Some 138) 470 675) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as R.
   pose proof (PtwLineResponse.joined d st 45 576 _ (RV.lit 576 0) _ 0 ltac:(lia) ltac:(lia) R
      ltac:(split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity])) as T.
   pose proof (PtwLineResponse.joined d st 4 621 (RV.lit 4 8) _ 8 _ ltac:(lia) ltac:(lia)
     ltac:(split;[lia|reflexivity]) T) as D.
   rewrite (choose 276965 492 368 625 (tap_expr 1 (Tap 194599 6 (Some 0) 487 88)) (join 625 621 (RV.lit 4 8) (join 621 576 (VExprPriSelectConstRange (node 277041) (RV.num 182) (RV.num 138)) (RV.lit 576 0))) (node 277042) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (RobFlags.bit_at _ _ H (Tap 194599 6 (Some 0) 487 88) ltac:(vm_compute;repeat constructor;discriminate))
    D (PhysicalPc.get _ _ H 277042 625 470 676 ltac:(vm_compute;auto))).
   destruct (pick st 1 (Tap 194599 6 (Some 0) 487 88)=?1);[apply read;lia|]. clear R T D.
 exact I. }
}
}
}
}
}
Qed.
End Run.
End PipelineLoadHeldMmLlcDispatch.

