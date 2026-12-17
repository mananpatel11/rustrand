// B5 — see ../SPEC.md
class C; rand bit b [64];
  constraint c { foreach (b[i]) { if (i % 8 != 0) b[i] != b[i-1]; if (i >= 8) b[i] != b[i-8]; } } endclass
module tb;
function automatic bit ok_b5(C o);
  for (int i = 0; i < 64; i++) begin if (i % 8 != 0 && o.b[i] == o.b[i-1]) return 0; if (i >= 8 && o.b[i] == o.b[i-8]) return 0; end
  return 1; endfunction

  initial begin
    C o = new;
    int n = 0, fail = 0, ok = 0;
    real acc = 0; int hist [4] = '{0, 0, 0, 0};
    void'($value$plusargs("n=%d", n));
    o.srandom(12345);
    for (int k = 0; k < n; k++) begin
      if (!o.randomize() || !(ok_b5(o))) begin fail++; continue; end
      ok++; acc += real'(o.b[0]);
      if (real'(o.b[0]) < 4) hist[int'(o.b[0])]++;
    end
    $display("RESULT n=%0d fail=%0d ok=%0d mean=%f h0=%0d h1=%0d h2=%0d h3=%0d", n, fail, ok, ok ? acc / ok : 0.0, hist[0], hist[1], hist[2], hist[3]);
    $finish;
  end
endmodule
