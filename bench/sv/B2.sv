// B2 — see ../SPEC.md
class C; rand bit [7:0] x, y; constraint c { x < 4; (x == 0) -> (y == 0); } endclass
module tb;

  initial begin
    C o = new;
    int n = 0, fail = 0, ok = 0;
    real acc = 0; int hist [4] = '{0, 0, 0, 0};
    void'($value$plusargs("n=%d", n));
    o.srandom(12345);
    for (int k = 0; k < n; k++) begin
      if (!o.randomize() || !(o.x < 4 && (o.x != 0 || o.y == 0))) begin fail++; continue; end
      ok++; acc += real'((o.x == 0));
      if (real'((o.x == 0)) < 4) hist[int'((o.x == 0))]++;
    end
    $display("RESULT n=%0d fail=%0d ok=%0d mean=%f h0=%0d h1=%0d h2=%0d h3=%0d", n, fail, ok, ok ? acc / ok : 0.0, hist[0], hist[1], hist[2], hist[3]);
    $finish;
  end
endmodule
