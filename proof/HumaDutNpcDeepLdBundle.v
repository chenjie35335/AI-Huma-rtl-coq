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
From Huma Require Import HumaDutNpcDeepLdLine HumaDutStq.
From Huma Require Import HumaDutNpcDeepLdPulse HumaDutNpcBankCheck HumaDutResultCheck HumaDutExLoadAgPath.
Import ReadZero ArbBus NpcDeepLdLine NpcDeepLdPulse.
Module NpcDeepLdBundle.
Import NpcBankCheck.
Record layout:=BusData {pathway:path;packet:link;load:link;incoming:bus;delayed:bus;corrected:bus}.
Definition d0:=BusData p0 (L 53013 651 538) (L 329507 744 752)
 (Cat (Zero 66)
 (Cat (Cat (Cat (Wire 7 (Tap 22774 165 (Some 158) 454 401))
 (Wire 32 (Tap 332906 32 None 650 798)))
 (Cat (Wire 32 (Tap 331441 32 None 650 816))
 (Zero 3)))
 (Cat (Cat (Wire 6 (Tap 22774 165 (Some 131) 454 401))
 (Wire 3 (Tap 22774 165 (Some 125) 454 401)))
 (Cat (Wire 82 (Tap 22774 165 (Some 38) 454 401))
 (Wire 26 (Tap 22774 165 (Some 0) 454 401))))))
 (Cat (Cat (Cat (Cat (Wire 32 (Tap 236402 32 None 849 430))
 (Wire 1 (Tap 236394 1 None 849 422)))
 (Cat (Wire 1 (Tap 236392 1 None 849 420))
 (Wire 32 (Tap 236393 32 None 849 421))))
 (Cat (Cat (Cat (Wire 7 (Tap 236387 7 None 849 415))
 (Wire 32 (Tap 236407 32 None 849 435)))
 (Cat (Wire 32 (Tap 236409 32 None 849 437))
 (Wire 1 (Tap 236388 1 None 849 416))))
 (Cat (Cat (Wire 1 (Tap 236389 1 None 849 417))
 (Wire 1 (Tap 236390 1 None 849 418)))
 (Cat (Wire 6 (Tap 236391 6 None 849 419))
 (Wire 1 (Tap 236398 1 None 849 426))))))
 (Cat (Cat (Cat (Cat (Wire 1 (Tap 236386 1 None 849 414))
 (Wire 1 (Tap 236405 1 None 849 433)))
 (Cat (Wire 1 (Tap 236406 1 None 849 434))
 (Wire 1 (Tap 236408 1 None 849 436))))
 (Cat (Cat (Wire 1 (Tap 236399 1 None 849 427))
 (Wire 3 (Tap 236395 3 None 849 423)))
 (Cat (Wire 7 (Tap 236396 7 None 849 424))
 (Wire 32 (Tap 236397 32 None 849 425)))))
 (Cat (Cat (Cat (Wire 5 (Tap 236384 5 None 849 412))
 (Wire 32 (Tap 236385 32 None 849 413)))
 (Cat (Wire 7 (Tap 236404 7 None 849 432))
 (Wire 6 (Tap 236411 6 None 849 439))))
 (Cat (Cat (Wire 1 (Tap 236410 1 None 849 438))
 (Wire 6 (Tap 236400 6 None 849 428)))
 (Cat (Wire 1 (Tap 236403 1 None 849 431))
 (Wire 5 (Tap 236401 5 None 849 429)))))))
 (Cat (Wire 199 (Tap 53013 257 (Some 58) 651 538)) (Cat (Wire 32 (Tap 53014 32 None 743 672)) (Wire 26 (Tap 53013 257 (Some 0) 651 538)))).
Definition d1:=BusData p1 (L 52993 651 537) (L 329512 744 751)
 (Cat (Zero 66)
 (Cat (Cat (Cat (Wire 7 (Tap 22613 165 (Some 158) 439 518))
 (Wire 32 (Tap 332982 32 None 650 797)))
 (Cat (Wire 32 (Tap 331491 32 None 650 815))
 (Zero 3)))
 (Cat (Cat (Wire 6 (Tap 22613 165 (Some 131) 439 518))
 (Wire 3 (Tap 22613 165 (Some 125) 439 518)))
 (Cat (Wire 82 (Tap 22613 165 (Some 38) 439 518))
 (Wire 26 (Tap 22613 165 (Some 0) 439 518))))))
 (Cat (Cat (Cat (Cat (Wire 32 (Tap 236373 32 None 849 401))
 (Wire 1 (Tap 236365 1 None 849 393)))
 (Cat (Wire 1 (Tap 236363 1 None 849 391))
 (Wire 32 (Tap 236364 32 None 849 392))))
 (Cat (Cat (Cat (Wire 7 (Tap 236358 7 None 849 386))
 (Wire 32 (Tap 236378 32 None 849 406)))
 (Cat (Wire 32 (Tap 236380 32 None 849 408))
 (Wire 1 (Tap 236359 1 None 849 387))))
 (Cat (Cat (Wire 1 (Tap 236360 1 None 849 388))
 (Wire 1 (Tap 236361 1 None 849 389)))
 (Cat (Wire 6 (Tap 236362 6 None 849 390))
 (Wire 1 (Tap 236369 1 None 849 397))))))
 (Cat (Cat (Cat (Cat (Wire 1 (Tap 236357 1 None 849 385))
 (Wire 1 (Tap 236376 1 None 849 404)))
 (Cat (Wire 1 (Tap 236377 1 None 849 405))
 (Wire 1 (Tap 236379 1 None 849 407))))
 (Cat (Cat (Wire 1 (Tap 236370 1 None 849 398))
 (Wire 3 (Tap 236366 3 None 849 394)))
 (Cat (Wire 7 (Tap 236367 7 None 849 395))
 (Wire 32 (Tap 236368 32 None 849 396)))))
 (Cat (Cat (Cat (Wire 5 (Tap 236355 5 None 849 383))
 (Wire 32 (Tap 236356 32 None 849 384)))
 (Cat (Wire 7 (Tap 236375 7 None 849 403))
 (Wire 6 (Tap 236382 6 None 849 410))))
 (Cat (Cat (Wire 1 (Tap 236381 1 None 849 409))
 (Wire 6 (Tap 236371 6 None 849 399)))
 (Cat (Wire 1 (Tap 236374 1 None 849 402))
 (Wire 5 (Tap 236372 5 None 849 400)))))))
 (Cat (Wire 199 (Tap 52993 257 (Some 58) 651 537)) (Cat (Wire 32 (Tap 52994 32 None 743 671)) (Wire 26 (Tap 52993 257 (Some 0) 651 537)))).
Definition d2:=BusData p2 (L 52973 651 536) (L 329515 744 750)
 (Cat (Zero 66)
 (Cat (Cat (Cat (Wire 7 (Tap 22454 165 (Some 158) 418 55))
 (Wire 32 (Tap 333048 32 None 650 796)))
 (Cat (Wire 32 (Tap 331571 32 None 650 814))
 (Zero 3)))
 (Cat (Cat (Wire 6 (Tap 22454 165 (Some 131) 418 55))
 (Wire 3 (Tap 22454 165 (Some 125) 418 55)))
 (Cat (Wire 82 (Tap 22454 165 (Some 38) 418 55))
 (Wire 26 (Tap 22454 165 (Some 0) 418 55))))))
 (Cat (Cat (Cat (Cat (Wire 32 (Tap 236344 32 None 849 372))
 (Wire 1 (Tap 236336 1 None 849 364)))
 (Cat (Wire 1 (Tap 236334 1 None 849 362))
 (Wire 32 (Tap 236335 32 None 849 363))))
 (Cat (Cat (Cat (Wire 7 (Tap 236329 7 None 849 357))
 (Wire 32 (Tap 236349 32 None 849 377)))
 (Cat (Wire 32 (Tap 236351 32 None 849 379))
 (Wire 1 (Tap 236330 1 None 849 358))))
 (Cat (Cat (Wire 1 (Tap 236331 1 None 849 359))
 (Wire 1 (Tap 236332 1 None 849 360)))
 (Cat (Wire 6 (Tap 236333 6 None 849 361))
 (Wire 1 (Tap 236340 1 None 849 368))))))
 (Cat (Cat (Cat (Cat (Wire 1 (Tap 236328 1 None 849 356))
 (Wire 1 (Tap 236347 1 None 849 375)))
 (Cat (Wire 1 (Tap 236348 1 None 849 376))
 (Wire 1 (Tap 236350 1 None 849 378))))
 (Cat (Cat (Wire 1 (Tap 236341 1 None 849 369))
 (Wire 3 (Tap 236337 3 None 849 365)))
 (Cat (Wire 7 (Tap 236338 7 None 849 366))
 (Wire 32 (Tap 236339 32 None 849 367)))))
 (Cat (Cat (Cat (Wire 5 (Tap 236326 5 None 849 354))
 (Wire 32 (Tap 236327 32 None 849 355)))
 (Cat (Wire 7 (Tap 236346 7 None 849 374))
 (Wire 6 (Tap 236353 6 None 849 381))))
 (Cat (Cat (Wire 1 (Tap 236352 1 None 849 380))
 (Wire 6 (Tap 236342 6 None 849 370)))
 (Cat (Wire 1 (Tap 236345 1 None 849 373))
 (Wire 5 (Tap 236343 5 None 849 371)))))))
 (Cat (Wire 199 (Tap 52973 257 (Some 58) 651 536)) (Cat (Wire 32 (Tap 52974 32 None 743 670)) (Wire 26 (Tap 52973 257 (Some 0) 651 536)))).
Definition d3:=BusData p3 (L 52953 651 535) (L 329546 744 749)
 (Cat (Zero 66)
 (Cat (Cat (Cat (Wire 7 (Tap 22296 165 (Some 158) 395 32))
 (Wire 32 (Tap 333242 32 None 650 795)))
 (Cat (Wire 32 (Tap 331624 32 None 650 813))
 (Zero 3)))
 (Cat (Cat (Wire 6 (Tap 22296 165 (Some 131) 395 32))
 (Wire 3 (Tap 22296 165 (Some 125) 395 32)))
 (Cat (Wire 82 (Tap 22296 165 (Some 38) 395 32))
 (Wire 26 (Tap 22296 165 (Some 0) 395 32))))))
 (Cat (Cat (Cat (Cat (Wire 32 (Tap 236315 32 None 849 343))
 (Wire 1 (Tap 236307 1 None 849 335)))
 (Cat (Wire 1 (Tap 236305 1 None 849 333))
 (Wire 32 (Tap 236306 32 None 849 334))))
 (Cat (Cat (Cat (Wire 7 (Tap 236300 7 None 849 328))
 (Wire 32 (Tap 236320 32 None 849 348)))
 (Cat (Wire 32 (Tap 236322 32 None 849 350))
 (Wire 1 (Tap 236301 1 None 849 329))))
 (Cat (Cat (Wire 1 (Tap 236302 1 None 849 330))
 (Wire 1 (Tap 236303 1 None 849 331)))
 (Cat (Wire 6 (Tap 236304 6 None 849 332))
 (Wire 1 (Tap 236311 1 None 849 339))))))
 (Cat (Cat (Cat (Cat (Wire 1 (Tap 236299 1 None 849 327))
 (Wire 1 (Tap 236318 1 None 849 346)))
 (Cat (Wire 1 (Tap 236319 1 None 849 347))
 (Wire 1 (Tap 236321 1 None 849 349))))
 (Cat (Cat (Wire 1 (Tap 236312 1 None 849 340))
 (Wire 3 (Tap 236308 3 None 849 336)))
 (Cat (Wire 7 (Tap 236309 7 None 849 337))
 (Wire 32 (Tap 236310 32 None 849 338)))))
 (Cat (Cat (Cat (Wire 5 (Tap 236297 5 None 849 325))
 (Wire 32 (Tap 236298 32 None 849 326)))
 (Cat (Wire 7 (Tap 236317 7 None 849 345))
 (Wire 6 (Tap 236324 6 None 849 352))))
 (Cat (Cat (Wire 1 (Tap 236323 1 None 849 351))
 (Wire 6 (Tap 236313 6 None 849 341)))
 (Cat (Wire 1 (Tap 236316 1 None 849 344))
 (Wire 5 (Tap 236314 5 None 849 342)))))))
 (Cat (Wire 199 (Tap 52953 257 (Some 58) 651 535)) (Cat (Wire 32 (Tap 52954 32 None 743 669)) (Wire 26 (Tap 52953 257 (Some 0) 651 535)))).

Definition config r:=if Stq.id (ok r)=?53001 then d0 else if Stq.id (ok r)=?52981 then d1 else if Stq.id (ok r)=?52961 then d2 else d3.
Definition pages:=[439;454;650;651;743;744;849;418;395].
Definition mask0:=map (fun n=>existsb (Z.eqb (Z.of_nat n)) pages) (seq 0 850).
Definition check f p :=
 busb f (incoming p) && busb f (delayed p) && busb f (corrected p) &&
 drive f (packet p) 257 (VExprCond (op (push (pathway p))) (ArbBus.expr (incoming p)) (ArbBus.expr (delayed p))) &&
 drive f (load p) (ArbBus.width (corrected p)) (keep (ArbBus.width (corrected p)) (ArbBus.expr (corrected p))).
Definition sink x w:=Tap (Stq.id x) w None (Stq.pg x) (Stq.ix x).
Definition latch_at p x o w:=Capture.ff w (sink x w) (t (load p) 257 o).
Definition wires r p:=pathway p=route r /\
 ArbBus.width (incoming p)=257 /\ ArbBus.width (delayed p)=257 /\ ArbBus.width (corrected p)=257 /\
 ArbBus.field (incoming p) 0 26=Some (Some (kind (route r))) /\
 ArbBus.field (incoming p) 26 82=Some (Some (t (channel (route r)) 165 38)) /\
 ArbBus.field (corrected p) 0 26=Some (Some (t (packet p) 257 0)) /\
 ArbBus.field (corrected p) 58 199=Some (Some (t (packet p) 257 58)) /\
 latch_at p (position r) 6 6 /\ latch_at p (ExLoadAgPath.rob (src r)) 19 7 /\
 latch_at p (ExLoadAgPath.epoch_in (src r)) 5 1 /\ latch_at p (ExLoadAgPath.fun_in (src r)) 102 3.
Lemma circuits:forallb (fun r=>check (ResultCheck.cache mask0) (config r)) ports=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins r:In r ports -> wires r (config r).
Proof. intros [<-|[<-|[<-|[<-|[]]]]];vm_compute;repeat constructor;discriminate. Qed.
Lemma valid_port r:In r ports -> let p:=config r in
 valid (incoming p) /\ valid (delayed p) /\ valid (corrected p) /\
 drives (packet p) 257 (VExprCond (op (push (pathway p))) (ArbBus.expr (incoming p)) (ArbBus.expr (delayed p))) /\
 from_output (id (load p)) (ReadZero.page (load p)) (idx (load p)) (corrected p).
Proof.
 intros I p. pose proof (proj1 (forallb_forall _ _) circuits r I) as C. fold p in C.
 unfold check in C. rewrite !andb_true_iff in C. destruct C as [[[[A B] D] E] F].
 exact (conj (bus_ok _ _ A) (conj (bus_ok _ _ B) (conj (bus_ok _ _ D)
   (conj (drive_ok _ _ _ _ E) (drive_ok _ _ _ _ F))))).
Qed.
End NpcDeepLdBundle.
