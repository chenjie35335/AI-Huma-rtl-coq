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
From Huma Require Import HumaDutPtwNextThreshold HumaDutPtwNextAddress HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextSelect.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutPtwNextPacked HumaDutPtwNextSelectCheck
  HumaDutWalkNextBarePhase HumaDutWalkNextBareIdle HumaDutPtwNextLookupRecords.
From Huma Require Import HumaDutPtwNextPpn HumaDutPtwNextResult HumaDutPtwNextPayload
  HumaDutPtwNextAligned HumaDutPtwNextObserved HumaDutPtwNextKeep HumaDutPtwNextValid
  HumaDutPtwNextPage HumaDutPtwNextDirect.
From Huma Require HumaWalkChecker.
From Huma Require Import HumaDutCsrIrq HumaDutPtwNextTranslated.
From Huma Require Import HumaDutPtwNextCanonical HumaDutSelect HumaDutPtwNextReady.
From Huma Require Import HumaDutPtwNextBypass.
From Huma Require Import HumaDutPipelineFetchSlowPath.
Import PipelineFetchSlowPath.
Module PipelineFetchSlowBits.
Import ArbBus StqWrite.
Record lane:=Lane { cmp:Z; init:Z; a:Z; b:Z; c:Z; e:Z; out:Z; ci:nat; ii:nat; ai:nat; bi:nat; ki:nat; ei:nat; oi:nat; inp:nat }.
Definition port n:=match n with
 | 0%nat => Lane 160058 329930 329931 329932 329933 329934 329935 201 410 368 896 200 613 344 1029
 | 1%nat => Lane 160059 329923 329924 329925 329927 329928 329929 202 409 367 895 199 612 343 1024
 | 2%nat => Lane 160061 329917 329918 329919 329920 329921 329922 203 408 366 894 198 611 342 1019
 | 3%nat => Lane 160062 329910 329911 329912 329914 329915 329916 204 407 365 893 197 610 341 1014
 | 4%nat => Lane 160064 329904 329905 329906 329907 329908 329909 205 406 364 892 196 609 340 1009
 | 5%nat => Lane 160065 329897 329898 329899 329901 329902 329903 206 405 363 891 195 608 339 1004
 | 6%nat => Lane 160068 329891 329892 329893 329894 329895 329896 207 404 362 890 194 607 338 999
 | 7%nat => Lane 160069 329884 329885 329886 329888 329889 329890 208 403 361 889 193 606 337 994
 | 8%nat => Lane 160071 329878 329879 329880 329881 329882 329883 209 402 360 888 192 605 336 989
 | 9%nat => Lane 160072 330065 330066 330067 330068 330069 330070 210 411 383 911 215 628 359 1128
 | _=>Lane 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 end.
Definition high:=Tap 271561 20 (Some 10) 874 309.
Definition packet :=
  (Cat (Cat (Cat (Wire 10 high)
    (Cat (Wire 1 (Tap 330070 1 None 156 359))
    (Wire 1 (Tap 329883 1 None 156 336))))
    (Cat (Cat (Wire 1 (Tap 329890 1 None 156 337))
    (Wire 1 (Tap 329896 1 None 156 338)))
    (Cat (Wire 1 (Tap 329903 1 None 156 339))
    (Wire 1 (Tap 329909 1 None 156 340)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 329916 1 None 156 341))
    (Wire 1 (Tap 329922 1 None 156 342)))
    (Cat (Wire 1 (Tap 329929 1 None 156 343))
    (Wire 1 (Tap 329935 1 None 156 344))))
    (Cat (Cat (Wire 1 (Tap 329942 1 None 156 345))
    (Wire 1 (Tap 329949 1 None 156 346)))
    (Cat (Wire 1 (Tap 329955 1 None 156 347))
    (Wire 1 (Tap 329962 1 None 156 348)))))
    (Cat (Cat (Cat (Wire 1 (Tap 329968 1 None 156 349))
    (Wire 1 (Tap 329975 1 None 156 350)))
    (Cat (Wire 1 (Tap 329981 1 None 156 351))
    (Wire 1 (Tap 329988 1 None 156 352))))
    (Cat (Cat (Wire 1 (Tap 329994 1 None 156 353))
    (Wire 1 (Tap 330001 1 None 156 354)))
    (Cat (Wire 1 (Tap 330007 1 None 156 355))
    (Wire 1 (Tap 330014 1 None 156 356))))))).

Definition vpn n:=Tap 158937 20 (Some (Z.of_nat n)) 110 171.
Definition ppn n:=Tap 271561 20 (Some (Z.of_nat n)) 874 309.
Definition level st:=flag st 271562.
Definition compare n:=VExprBinOp VBinLt (sign (RV.num (12+Z.of_nat n))) (sign (node 160077)).
Definition low n st:=if level st then pick st 1 (vpn n) else pick st 1 (ppn n).
Definition inp_id r:=380596+Z.of_nat (inp r).
Definition checked n:=let r:=port n in let k:=inp_id r in
 ArbBus.field packet (12+Z.of_nat n) 1=Some (Some (Tap (out r) 1 None 156 (oi r))) /\
 row_at cells 96 (ci r)=Some (assignment (cmp r) 1 (compare n)) /\
 proper 1 (vpn n) /\ proper 1 (ppn n) /\
 row_at cells 115 (ii r)=Some (assignment (init r) 1 (VExprCond (node (cmp r)) (tap_expr 1 (vpn n)) (tap_expr 1 (ppn n)))) /\
 row_at cells 124 (ai r)=Some (assignment (a r) 1 (VExprCond (node 160041) (node k) (node (init r)))) /\
 row_at cells 129 (bi r)=Some (assignment (b r) 1 (VExprCond (node 160024) (node (a r)) (node (k+1)))) /\
 row_at cells 131 (ki r)=Some (assignment (c r) 1 (VExprCond (node 159374) (node (b r)) (node (k+2)))) /\
 row_at cells 133 (ei r)=Some (assignment (e r) 1 (VExprCond (tap_expr 1 request) (node (c r)) (node (k+3)))) /\
 row_at cells 156 (oi r)=Some (assignment (out r) 1 (VExprCond (node 160023) (node (k+4)) (node (e r)))) /\
 input_at k 8 (inp r) /\ input_at (k+1) 8 (S (inp r)) /\ input_at (k+2) 8 (S (S (inp r))) /\
 input_at (k+3) 8 (S (S (S (inp r)))) /\ input_at (k+4) 8 (S (S (S (S (inp r))))).
Lemma valid_lane n:(n<10)%nat -> checked n.
Proof. intro I. do 10 (destruct n;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma cert:valid packet /\
 row_at cells 157 327=Some (assignment 330025 32 (VExprCond (node 160041) (RV.lit 32 0) (expr packet))).
Proof. vm_compute;repeat constructor;discriminate. Qed.
End PipelineFetchSlowBits.
