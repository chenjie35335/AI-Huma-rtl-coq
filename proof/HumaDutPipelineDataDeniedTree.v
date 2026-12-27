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
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextValid HumaDutPtwNextKeep HumaDutPtwNextAligned.
From Huma Require Import HumaDutPtwNextControl HumaDutPtwNextTags HumaDutPtwNextClass.
Import PtwControl PtwTags PtwClass.
From Huma Require Import HumaDutPtwNextPayload HumaDutMatchFtqLogic.
From Huma Require HumaWalkPte HumaPtw.
Import PtwPayload.
From Huma Require Import HumaDutPtwNextResult.
From Huma Require HumaPtwAccess.
From Huma Require Import HumaDutPtwNextAccess.
Import PtwAccess.
From Coq Require Import btauto.Btauto.
From Huma Require Import HumaDutPtwNextData HumaDutPtwNextDPaths HumaDutStqWrite.
From Huma Require Import HumaDutPipelineDataPermPins.
From Huma Require Import HumaDutPipelineDataPermGate HumaDutPtwNextDChoice HumaDutPtwNextDSolve HumaDutPtwNextDrobCheck
 HumaDutNpcDeepLoadTlbAlive HumaDutNpcDeepStaTlbAlive HumaDutNpcDeepLoadTlbReply HumaDutNpcDeepStaTlbReply
 HumaDutNpcDeepLoadTlbPort HumaDutNpcDeepStaTlbPort HumaDutNpcDeepLoadTlbLane HumaDutNpcDeepStaTlbLane
 HumaDutNpcDeepStaTlbMode HumaDutPipelineDataBypassConsumed.
From Huma Require Import HumaDutPtwNextDChain HumaDutPipelineDataPermChosen HumaDutArbBus HumaDutPtwNextLanes.
Module PipelineDataDeniedTree.
Import ArbBus PtwDrobCheck PtwDPaths PtwDChoice PtwDChain PtwDSolve PipelineDataPermPins PipelineDataPermChosen.
Definition high i:=nth i [
(Mux (L 288632 571 3) 1 (full (L 90523 565 125) 1) (Free (L 370957 3 1785)) (Live (Wire 1 (full (L 288631 568 585) 1))) Stop
    (Mux (L 288631 568 585) 1 (ReadZero.t (L 288715 541 564) 60 58) (Live (Wire 1 (full (L 288630 565 126) 1))) (Free (L 370956 3 1784))
    (Mux (L 288630 565 126) 1 (full (L 90067 309 72) 1) (Live (Wire 1 (full (L 288629 552 68) 1))) (Free (L 370955 3 1783))
    (Mux (L 288629 552 68) 1 (full (L 90524 541 335) 1) (Live (Wire 1 (full (L 288628 129 698) 1))) (Free (L 370954 3 1782))
    (Mux (L 288628 129 698) 1 (full (L 90536 124 177) 1) One (Live (Zero 1)) Stop Stop) Stop) Stop) Stop));
(Mux (L 287341 763 304) 1 (full (L 91070 761 76) 1) (Free (L 370343 3 1171)) (Live (Wire 1 (full (L 287340 754 193) 1))) Stop
    (Mux (L 287340 754 193) 1 (ReadZero.t (L 287416 750 58) 60 58) (Live (Wire 1 (full (L 287339 750 52) 1))) (Free (L 370342 3 1170))
    (Mux (L 287339 750 52) 1 (ReadZero.t (L 288483 744 538) 122 0) (Live (Wire 1 (full (L 287337 555 66) 1))) (Free (L 370341 3 1169))
    (Mux (L 287337 555 66) 1 (full (L 91071 541 696) 1) (Live (Wire 1 (full (L 287336 129 700) 1))) (Free (L 370340 3 1168))
    (Mux (L 287336 129 700) 1 (full (L 91083 124 178) 1) One (Live (Zero 1)) Stop Stop) Stop) Stop) Stop));
(Mux (L 286786 784 290) 1 (full (L 91615 784 239) 1) (Free (L 370069 3 897)) (Live (Wire 1 (full (L 286785 784 77) 1))) Stop
    (Mux (L 286785 784 77) 1 (ReadZero.t (L 286865 783 213) 60 58) (Live (Wire 1 (full (L 286784 783 207) 1))) (Free (L 370068 3 896))
    (Mux (L 286784 783 207) 1 (ReadZero.t (L 287192 783 32) 122 0) (Live (Wire 1 (full (L 286783 557 217) 1))) (Free (L 370067 3 895))
    (Mux (L 286783 557 217) 1 (full (L 91616 542 279) 1) (Live (Wire 1 (full (L 286781 129 702) 1))) (Free (L 370066 3 894))
    (Mux (L 286781 129 702) 1 (full (L 91629 124 179) 1) One (Live (Zero 1)) Stop Stop) Stop) Stop) Stop));
(Mux (L 286159 787 597) 1 (full (L 92143 787 490) 1) (Free (L 369759 3 587)) (Live (Wire 1 (full (L 286158 787 397) 1))) Stop
    (Mux (L 286158 787 397) 1 (ReadZero.t (L 286237 787 274) 60 58) (Live (Wire 1 (full (L 286157 787 268) 1))) (Free (L 369758 3 586))
    (Mux (L 286157 787 268) 1 (ReadZero.t (L 286634 787 198) 122 0) (Live (Wire 1 (full (L 286156 560 217) 1))) (Free (L 369757 3 585))
    (Mux (L 286156 560 217) 1 (full (L 92144 542 638) 1) (Live (Wire 1 (full (L 286155 129 704) 1))) (Free (L 369756 3 584))
    (Mux (L 286155 129 704) 1 (full (L 92157 124 180) 1) One (Live (Zero 1)) Stop Stop) Stop) Stop) Stop));
(Mux (L 285572 795 33) 1 (full (L 92685 794 865) 1) (Free (L 369503 3 331)) (Live (Wire 1 (full (L 285571 794 838) 1))) Stop
    (Mux (L 285571 794 838) 1 (ReadZero.t (L 285654 794 793) 60 58) (Live (Wire 1 (full (L 285570 794 787) 1))) (Free (L 369502 3 330))
    (Mux (L 285570 794 787) 1 (ReadZero.t (L 286013 794 742) 122 0) (Live (Wire 1 (full (L 285569 514 348) 1))) (Free (L 369501 3 329))
    (Mux (L 285569 514 348) 1 (full (L 92686 512 374) 1) (Live (Wire 1 (full (L 285568 130 1114) 1))) (Free (L 369500 3 328))
    (Mux (L 285568 130 1114) 1 (full (L 92700 129 685) 1) One (Live (Zero 1)) Stop Stop) Stop) Stop) Stop));
(Mux (L 285044 802 67) 1 (full (L 93226 801 628) 1) (Free (L 369239 3 67)) (Live (Wire 1 (full (L 285043 801 476) 1))) Stop
    (Mux (L 285043 801 476) 1 (ReadZero.t (L 285122 801 433) 60 58) (Live (Wire 1 (full (L 285042 801 427) 1))) (Free (L 369238 3 66))
    (Mux (L 285042 801 427) 1 (ReadZero.t (L 285424 801 383) 122 0) (Live (Wire 1 (full (L 285041 515 69) 1))) (Free (L 369237 3 65))
    (Mux (L 285041 515 69) 1 (full (L 93227 512 665) 1) (Live (Wire 1 (full (L 285040 130 1116) 1))) (Free (L 369236 3 64))
    (Mux (L 285040 130 1116) 1 (full (L 93240 129 686) 1) One (Live (Zero 1)) Stop Stop) Stop) Stop) Stop));
(Mux (L 284520 806 213) 1 (full (L 93952 805 582) 1) (Free (L 368969 2 2096)) (Live (Wire 1 (full (L 284519 805 301) 1))) Stop
    (Mux (L 284519 805 301) 1 (ReadZero.t (L 284593 805 192) 60 58) (Live (Wire 1 (full (L 284518 805 186) 1))) (Free (L 368968 2 2095))
    (Mux (L 284518 805 186) 1 (ReadZero.t (L 284900 805 139) 122 0) (Live (Wire 1 (full (L 284517 516 69) 1))) (Free (L 368967 2 2094))
    (Mux (L 284517 516 69) 1 (full (L 93953 513 1) 1) (Live (Wire 1 (full (L 284516 130 1118) 1))) (Free (L 368966 2 2093))
    (Mux (L 284516 130 1118) 1 (full (L 93975 129 687) 1) One (Live (Zero 1)) Stop Stop) Stop) Stop) Stop))] Stop.
Fixpoint replace_low (key:Z) (z p:path):path:=
 match p with
 | Stop=>Stop
 | Mux l w u a b x y=>if id l=?key then z else
    Mux l w u a b (replace_low key z x) (replace_low key z y)
 end.
Definition flow i:=replace_low (nth i [288637;287346;286791;286165;285578;285049;284525] 0) (high i) (tree i).
Definition bad i:=nth i [90536;91083;91629;92157;92700;93240;93975] 0.
Definition node_at i (c:bool):point:=if c then (id(code(lane i)),1) else (bad i,0).
Definition guards i c:facts:=[((id (bank i),0),c);(node_at i c,false);((id(offp i),0),false);((id(canon i),0),false)].
Definition test f g i c:=PtwDChoice.check f g (flow i) (guards i c) (Some(id(outp i),1)).
Lemma checked:forallb (fun i=>let f:=cache cells (NpcDeepLoadTlbAlive.pages ++ NpcDeepStaTlbAlive.pages) in
 let g:=cache inputs [2;3]%nat in test f g i true && test f g i false) (seq 0 7)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma branch d st i (H:observed d st) (U:routed d st) (I:(i<7)%nat)
 (O:flag st (id(offp i))=false) (N:flag st (id(canon i))=false)
 (Hi:sense st (id(outp i),1)=true):
 sense st (node_at i (cached st i))=true.
Proof.
 destruct (sense st (node_at i (cached st i))) eqn:A;[reflexivity|].
 pose proof (proj1 (forallb_forall _ _) checked i (proj2(in_seq 7 0 i) ltac:(lia))) as Y.
 apply andb_prop in Y as [Y1 Y0].
 assert (W:atwidth (bank i) 1 /\ atwidth (offp i) 1 /\ atwidth (canon i) 1) by (clear - I;do 7 (destruct i;[vm_compute;repeat constructor|]);lia).
 destruct W as (W1&W2&W3).
 assert (F:holds st (guards i (cached st i))).
 { intros p b [G|[G|[G|[G|[]]]]];injection G as <- <-.
   - exact (NpcDeepLoadTlbPort.sense_of _ _ _ H W1).
   - exact A.
   - exact (eq_trans (NpcDeepLoadTlbPort.sense_of _ _ _ H W2) O).
   - exact (eq_trans (NpcDeepLoadTlbPort.sense_of _ _ _ H W3) N). }
 unfold test in Y1,Y0. rewrite PtwDSolve.restore in Y1,Y0.
 assert (E:sense st (id(outp i),1)=false).
 { destruct (cached st i);[exact (PtwDChoice.sound _ _ H U _ _ _ F Y1)|exact (PtwDChoice.sound _ _ H U _ _ _ F Y0)]. }
 congruence.
Qed.
End PipelineDataDeniedTree.
